import Midfall.Compiler.Weights.Interval

/-! Primitive steps for constructive execution of Lagrange.yul and the
batch inverter. All operations below are steps of the EVM dialect. -/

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

open Midfall.LoweringV3.LagrangeRows (frWord_mul frWord_add frWord_sub)
open Midfall.LoweringV3.BatchInvert (ofNat_sub_of_le)
open Vm.Execution (r_bound)
open Opening (word_val)

abbrev Expr := YulSemantics.Expr YulSemantics.EVM.Op
abbrev Stmt := YulSemantics.Stmt YulSemantics.EVM.Op

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {V W U : VEnv (Dialect c gas)} {s t u : EvmState} {e d : Expr} {p q : Nat}
    {v : U256} {x y : FrR} {name : String} {init post body : Body}

abbrev Eval (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (s : EvmState)
    (e : Expr) (w : U256) (t : EvmState) :=
  EvalExpr (Dialect c gas) f V s e (.vals [w] t)

abbrev Run (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (s : EvmState)
    (b : Body) (W : VEnv (Dialect c gas)) (t : EvmState) :=
  ExecStmts (Dialect c gas) f V s b W t .normal

abbrev One (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (s : EvmState)
    (st : Stmt) (W : VEnv (Dialect c gas)) (t : EvmState) :=
  ExecStmt (Dialect c gas) f V s st W t .normal

abbrev Loop (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) (s : EvmState)
    (cond : Expr) (post body : Body) (W : VEnv (Dialect c gas)) (t : EvmState) :=
  ExecLoop (Dialect c gas) f V s cond post body W t .normal

theorem declare (name : String) (he : Eval f V s e v t) :
    One f V s (ylet name e) ((name,v)::V) t := Step.letVal he rfl

theorem assign (name : String) (he : Eval f V s e v t) :
    One f V s (yset name e) (V.set name v) t := Step.assignVal he rfl

theorem deref (hp : Eval f V s e (word p) s) (hb : p < 2^256)
    (hv : heap s p = v) :
    Eval f V s (yop .mload [e]) v (touchMemory s p 32) := by
  refine Step.builtinOk (Step.argsCons Step.argsNil hp) ?_
  have h := LoweringV2.pfxOkMload (c := c) (g := gas) (st := s) (word p)
  rw [word_val hb] at h
  rw [← hv]
  exact h

theorem cdata (hp : Eval f V s e (word p) s) (hb : p < 2^256)
    (hv : wordFrom s.env.calldata p = v) :
    Eval f V s (yop .calldataload [e]) v s := by
  have he : Eval f V s (yop .calldataload [e]) (wordFrom s.env.calldata (word p).toNat) s :=
    Step.builtinOk (Step.argsCons Step.argsNil hp) rfl
  rwa [word_val hb, hv] at he

theorem put (hp : Eval f V t e (word p) t) (hb : p < 2^256) (hv : Eval f V s d v t) :
    One f V s (yexpr (yop .mstore [e,d])) V (store t p v) := by
  refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hv) hp) ?_)
  have h := LoweringV2.pfxOkMstore (c := c) (g := gas) (st := t) (word p) v
  rw [word_val hb] at h
  exact h

theorem add (hp : Eval f V s e (word p) s) (hq : Eval f V s d (word q) s) :
    Eval f V s (yop .add [e,d]) (word (p+q)) s := by
  rw [word, BitVec.ofNat_add]
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hq) hp) rfl

theorem sub (hp : Eval f V s e (word p) s) (hq : Eval f V s d (word q) s)
    (h : q ≤ p) (hb : p < 2^256) :
    Eval f V s (yop .sub [e,d]) (word (p-q)) s := by
  rw [word, ← ofNat_sub_of_le _ _ h hb]
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hq) hp) rfl

theorem plus (hr : V.get "r" = some (word r))
    (hx : Eval f V t e (frWord x) u) (hy : Eval f V s d (frWord y) t) :
    Eval f V s (yop .addmod [e,d,yvar "r"]) (frWord (x+y)) u := by
  rw [frWord_add r_bound]
  exact Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil (Step.var hr)) hy) hx) rfl

theorem times (hr : V.get "r" = some (word r))
    (hx : Eval f V t e (frWord x) u) (hy : Eval f V s d (frWord y) t) :
    Eval f V s (yop .mulmod [e,d,yvar "r"]) (frWord (x*y)) u := by
  rw [frWord_mul r_bound]
  exact Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil (Step.var hr)) hy) hx) rfl

theorem minus (hr : V.get "r" = some (word r))
    (hx : Eval f V s e (frWord x) s) (hy : Eval f V s d (frWord y) s) :
    Eval f V s (yop .addmod [e,yop .sub [yvar "r",d],yvar "r"]) (frWord (x-y)) s := by
  have hn : Eval f V s (yop .sub [yvar "r",d]) (word r - frWord y) s :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hy) (Step.var hr)) rfl
  rw [frWord_sub r_bound]
  exact Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil (Step.var hr)) hn) hx) rfl

theorem lt_step (hp : Eval f V s e (word p) s) (hq : Eval f V s d (word q) s)
    (hb : p < 2^256) (hc : q < 2^256) :
    Eval f V s (yop .lt [e,d]) (b2w (decide (p < q))) s := by
  have he : Eval f V s (yop .lt [e,d]) (b2w ((word p).ult (word q))) s :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hq) hp) rfl
  have h : (word p).ult (word q) = decide (p < q) := by
    rw [Bool.eq_iff_iff, BitVec.ult_iff_toNat_lt, word_val hb, word_val hc, decide_eq_true_eq]
  rwa [h] at he

theorem lt_true (hp : Eval f V s e (word p) s) (hq : Eval f V s d (word q) s)
    (h : p < q) (hb : q < 2^256) :
    Eval f V s (yop .lt [e,d]) 1 s := by
  have he := lt_step hp hq (h.trans hb) hb
  rw [decide_eq_true h] at he
  exact he

theorem lt_false (hp : Eval f V s e (word p) s) (hq : Eval f V s d (word q) s)
    (h : q ≤ p) (hb : p < 2^256) :
    Eval f V s (yop .lt [e,d]) 0 s := by
  have he := lt_step hp hq hb (h.trans_lt hb)
  rw [decide_eq_false (Nat.not_lt.mpr h)] at he
  exact he

theorem guard (hr : V.get "r" = some (word r)) (hx : V.get name = some (frWord x)) (b : Body) :
    One f V s (yif (yop .iszero [yop .lt [yvar name,yvar "r"]]) b) V s := by
  have hlt : (frWord x).ult (word r) = true := by
    rw [BitVec.ult_iff_toNat_lt,word_val r_bound]
    exact frWord_toNat_lt r_bound _
  have he : Eval f V s (yop .lt [yvar name,yvar "r"]) (b2w ((frWord x).ult (word r))) s :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (Step.var hr)) (Step.var hx)) rfl
  rw [hlt] at he
  exact Opening.guard_skipped he (by decide) b

theorem iter (h : Eval f V s e 1 s) (hb : One f V s (.block body) W t)
    (hp : One f W t (.block post) U t) {Z : VEnv (Dialect c gas)}
    (rest : Loop f U t e post body Z u) :
    Loop f V s e post body Z u :=
  Step.loopStep h (by change (1 : U256) ≠ 0; decide) hb (.inl rfl) hp rest

theorem scoped_for {A : VEnv (Dialect c gas)} (hi : Run (hoist (Dialect c gas) init :: f) V s init A t)
    (hl : Loop (hoist (Dialect c gas) init :: f) A t e post body W u)
    (hr : restore V W = U) :
    One f V s (yfor init e post body) U u := by
  subst U
  exact Step.forLoop hi hl

theorem restore_keep {V W : VEnv (Dialect c gas)} (h : W.length = V.length) :
    restore V W = W := by simp [restore, h]

theorem restore_pop {V W : VEnv (Dialect c gas)} (h : W.length = V.length) (x : String × U256) :
    restore V (x::W) = W := by simp [restore, h]

#assert_axioms deref [propext, Quot.sound] native []
#assert_axioms plus [propext, Classical.choice, Quot.sound] native []
#assert_axioms times [propext, Classical.choice, Quot.sound] native []
#assert_axioms minus [propext, Classical.choice, Quot.sound] native []
#assert_axioms iter [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

