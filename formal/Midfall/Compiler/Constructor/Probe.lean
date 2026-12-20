import Midfall.Compiler.Constructor.Test
import Midfall.Compiler.Opening.External

/-!
Operational model of each probe. Requests use the actual gas, target
and memory slice. Responses update the local output window and the
entire return-data buffer. Every probe uses STATICCALL.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

variable {c : ExternalCalls} {g : ExternalGas} {l : Layout}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}
  {s t u : EvmState} {p q n : Nat}


theorem Layout.Fits.wide {l : Layout} (h : l.Fits) : l.wide < 2^256 := by
  unfold Layout.Fits Layout.width Layout.words at h
  omega

theorem Layout.Fits.width {l : Layout} (h : l.Fits) : l.width < 2^256 := by
  unfold Layout.Fits scratch at h
  omega

namespace Probe

def base (l : Layout) : Probe → Nat
  | .wide => l.wide
  | _ => scratch

def dest (a : Probe) := scratch+a.out.getD 0

def Sourced (l : Layout) (a : Probe) (V : VEnv (Dialect c g)) : Prop :=
  VEnv.get V a.src = some (word (a.base l))

def request (l : Layout) (a : Probe) (s : EvmState) : CallRequest :=
  { kind := .staticcall, gas := word (a.gas l), target := word a.target, value := 0,
    input := readBytes s.memory (a.base l) (a.length l) }

def reply (l : Layout) (a : Probe) (s : EvmState) (resp : CallResponse) : EvmState :=
  finishCall .staticcall s resp (a.base l) (a.length l) a.dest a.size

def after (a : Probe) (t : EvmState) : EvmState :=
  match a.test with
  | none => t
  | some k => k.after t

/-- The negative subgroup probe inspects only the failure flag.
All other probes require success, the expected buffer length and
a passing known-answer test on the post-call memory. -/
def Passed (a : Probe) (t : EvmState) (resp : CallResponse) : Prop :=
  match a.test with
  | none => resp.success = false
  | some k => resp.success = true ∧ word resp.returndata.length = word a.size ∧
      k.eval t.memory = 0

variable {a : Probe} {resp : CallResponse}

theorem base_lt (a : Probe) (hl : l.Fits) : a.base l < 2^256 := by
  cases a <;> simp only [base] <;> first | exact hl.wide | decide

theorem dest_lt (a : Probe) : a.dest < 2^256 := by cases a <;> decide

theorem length_lt (a : Probe) (hl : l.Fits) : a.length l < 2^256 := by
  cases a <;> simp only [length] <;> first | exact hl.width | decide

theorem size_lt (a : Probe) : a.size < 2^256 := by cases a <;> decide

theorem after_unchanged (a : Probe) (s : EvmState) :
    Frame s (a.after s) ∧ (a.after s).memory = s.memory := by
  unfold after
  split
  · exact ⟨Frame.refl _,rfl⟩
  · exact Test.unchanged _ _

theorem reply_frame (a : Probe) (l : Layout) (s : EvmState) (resp : CallResponse) :
    Frame s (a.reply l s resp) :=
  ⟨Yul.Bridge.finishCall_staticcall_worldEq .., LoweringV3.ModexpGeneral.finishCall_staticcall_env ..,
    Yul.Bridge.finishCall_staticcall_halted ..⟩

theorem reply_outside (a : Probe) (l : Layout) (s : EvmState) (resp : CallResponse) :
    Outside s (a.reply l s resp) a.dest a.size :=
  fun i hi => LoweringV3.ScalarInvSummary.finishCall_memory_outside _ _ _ _ i hi

theorem eval_call (f : FunEnv (Dialect c g)) (hl : l.Fits) (h : Bound V)
    (hs : a.Sourced l V) (hc : c.Call (a.request l s) s resp) :
    EvalExpr (Dialect c g) f V s (a.call l) (.vals [resp.flag] (a.reply l s resp)) := by
  have ho : EvalExpr (Dialect c g) f V s (addr a.out) (.vals [word a.dest] s) :=
    addr_eval h a.out
  refine Step.builtinOk (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ a.size)) ho)
    (number_eval _ _ _ (a.length l))) (Step.var (x := a.src) hs))
    (number_eval _ _ _ a.target)) (number_eval _ _ _ (a.gas l))) ?_
  refine ⟨resp,?_,?_⟩
  · rw [word_nat (a.base_lt hl),word_nat (a.length_lt hl)]
    exact hc
  · rw [word_nat (a.base_lt hl),word_nat (a.length_lt hl),
      word_nat a.dest_lt,word_nat a.size_lt]
    rfl

theorem eval_iszero {e : Expr} {w : U256} (he : EvalExpr (Dialect c g) f V s e (.vals [w] t)) :
    EvalExpr (Dialect c g) f V s (.builtin .iszero [e]) (.vals [b2w (w=0)] t) :=
  Step.builtinOk (Step.argsCons Step.argsNil he) rfl

theorem eval_size (a : Probe) (f : FunEnv (Dialect c g)) (V : VEnv (Dialect c g)) (t : EvmState) :
    EvalExpr (Dialect c g) f V t a.sizeCheck
      (.vals [b2w (b2w (word t.returndata.length = word a.size) = 0)] t) := by
  have h : EvalExpr (Dialect c g) f V t (.builtin .returndatasize [])
      (.vals [word t.returndata.length] t) := Step.builtinOk Step.argsNil rfl
  exact eval_iszero (Step.builtinOk (Step.argsCons
    (Step.argsCons Step.argsNil (number_eval f V t a.size)) h) rfl)

#assert_axioms eval_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms eval_size [propext, Classical.choice, Quot.sound] native []

end Probe

end Midfall.CheckedGenerator.Constructor
