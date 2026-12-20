import Midfall.Compiler.Weights.Domain

/-! Repeated squaring in the open EVM semantics, with the exact scope
of the Solidity index variable and the actual VK loads. -/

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

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {V : VEnv (Dialect c gas)} {s : EvmState} {w : Config} {p q i : Nat}
    {x xn omega base weight common value : FrR}

abbrev Vars := List (String × U256)

def squareVars (V : Vars) (w : Config) (x xn : FrR) : Vars :=
  [("x_n",frWord xn),("x",frWord x),("k",word w.k)] ++ V

def idxVars (V : Vars) (w : Config) (x xn : FrR) (i : Nat) : Vars :=
  ("idx",word i)::squareVars V w x xn

def firstVars (V : Vars) (w : Config) (x xn omega : FrR) (p : Nat) : Vars :=
  [("mptr_end",word w.stop),("mptr",word p),("omega",frWord omega)] ++ squareVars V w x xn

def testVars (V : Vars) (w : Config) (x xn omega : FrR) (p : Nat) : Vars :=
  ("x_n_minus_1",frWord (xn-1))::firstVars V w x xn omega p

def secondVars (V : Vars) (w : Config) (x xn omega common : FrR) (p : Nat) : Vars :=
  ("l_i_common",frWord common)::testVars V w x xn omega p

def blindVars (V : Vars) (w : Config) (x xn omega common blind : FrR) (p : Nat) : Vars :=
  [("l_i_cptr",word p),("l_blind",frWord blind)] ++ secondVars V w x xn omega common w.stop

def publicVars (V : Vars) (w : Config) (x xn omega common blind value : FrR) (p : Nat) : Vars :=
  ("instance_eval",frWord value)::blindVars V w x xn omega common blind p

theorem Fits.k_bound (h : Fits w) : w.k < 2^256 := Nat.lt_trans h.k (by decide)

theorem Fits.read_bounds (h : Fits w) :
    w.x < 2^256 ∧ w.omega < 2^256 ∧ w.first < 2^256 ∧ w.weight < 2^256 ∧
    w.d < 2^256 ∧ w.scratch < 2^256 := by
  have := h.bounds
  have hv := h.vk
  have hx := h.x
  unfold Config.omega Config.first Config.weight
  omega

theorem square_step (hr : V.get "r" = some (word r)) :
    One f (idxVars V w x xn i) s (.block Config.squareBody)
      (idxVars V w x (xn*xn) i) s := by
  refine Sequence.scope (W := idxVars V w x (xn*xn) i) ?_ (restore_keep rfl)
  unfold Config.squareBody
  exact Step.seqCons (assign _ (times (x := xn) (y := xn) hr (Step.var rfl) (Step.var rfl))) Step.seqNil

theorem square_tick :
    One f (idxVars V w x xn i) s (.block Config.squarePost)
      (idxVars V w x xn (i+1)) s := by
  refine Sequence.scope (W := idxVars V w x xn (i+1)) ?_ (restore_keep rfl)
  unfold Config.squarePost
  exact Step.seqCons (assign _ (add (p := i) (Step.var rfl) (number_eval _ _ _ 1))) Step.seqNil

theorem square_loop (hr : V.get "r" = some (word r)) (hf : Fits w) (n : Nat) (h : i+n=w.k) :
    Loop f (idxVars V w x xn i) s Config.squareTest Config.squarePost Config.squareBody
      (idxVars V w x (xn ^ (2^n : Nat)) w.k) s := by
  induction n generalizing i xn with
  | zero =>
    rw [Nat.add_zero] at h
    subst i
    rw [pow_zero, pow_one]
    exact Step.loopDone (lt_false (p := w.k) (q := w.k) (Step.var rfl) (Step.var rfl)
      le_rfl hf.k_bound) rfl
  | succ n ih =>
    rw [pow_succ', pow_mul, pow_two]
    refine iter (lt_true (p := i) (q := w.k) (Step.var rfl) (Step.var rfl)
      (by omega) hf.k_bound) (square_step hr) square_tick ?_
    exact ih (by omega)

theorem square_exec (hr : V.get "r" = some (word r)) (hf : Fits w) :
    One f (squareVars V w x x) s Config.square
      (squareVars V w x (x ^ (2^w.k : Nat))) s := by
  have hi : Run ([]::f) (squareVars V w x x) s [ylet "idx" (ylit 0)] (idxVars V w x x 0) s :=
    Sequence.cons (declare _ (number_eval _ _ _ 0))
  unfold Config.square
  exact scoped_for hi (square_loop hr hf w.k (Nat.zero_add _)) (restore_pop rfl _)

def afterStart (w : Config) (s : EvmState) := touchMemory (touchMemory s w.x 32) w.omega 32

theorem start_exec (hr : V.get "r" = some (word r)) (hf : Fits w)
    (hx : heap s w.x = frWord x) (ho : heap s w.omega = frWord omega)
    (hxn : xn = x ^ (2^w.k : Nat)) :
    Run f V s w.start (firstVars V w x xn omega w.d) (afterStart w s) := by
  subst xn
  unfold Config.start
  refine Step.seqCons (declare _ (number_eval _ _ _ w.k)) ?_
  refine Step.seqCons (declare _ (deref (number_eval _ _ _ _) hf.read_bounds.1 hx)) ?_
  refine Step.seqCons (declare _ (Step.var (v := frWord x) rfl)) ?_
  refine Step.seqCons (square_exec hr hf) ?_
  refine Step.seqCons (declare _ (deref (number_eval _ _ _ _) hf.read_bounds.2.1 ho)) ?_
  refine Step.seqCons (declare _ (number_eval _ _ _ w.d)) ?_
  refine Step.seqCons (declare _ (add (p := w.d) (Step.var rfl) (number_eval _ _ _ (w.count*32)))) ?_
  rw [Nat.mul_comm w.count]
  exact Step.seqNil

theorem start_writes (s : EvmState) (w : Config) (p q : Nat) :
    Writes s (afterStart w s) p q :=
  (Writes.touch _ _ _ _).trans (Writes.touch _ _ _ _)

#assert_axioms square_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms start_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

