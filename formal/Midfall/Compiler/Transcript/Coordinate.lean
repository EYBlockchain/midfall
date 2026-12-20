import Midfall.Compiler.Transcript.Squeeze

/-! The reverse direction of the raw point range checks. Every canonical
padded coordinate takes the passing branch in the actual helper. -/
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

open Midfall.Lowering.GenAst (yop yvar ylit yexpr ycall yif)
variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}
variable {tm : Nat} {buf ptr v : U256} {es : List Expr}

def panic : Block := [yexpr (ycall "fail" [ylit encodingErr])]

def coordinate (upper lower : String) : Stmt :=
  yif (yop .iszero [yop .or
    [ yop .lt [yvar upper, ylit hi]
    , yop .and [yop .eq [yvar upper, ylit hi],
        yop .iszero [yop .gt [yvar lower, ylit lo]]] ]]) panic

theorem coordinate_ok {h l : U256} (bound : h.toNat * 2^256 + l.toNat < pBase) :
    b2w (decide ((b2w (h.ult (word hi)) ||| (b2w (h = word hi) &&&
      b2w (decide (b2w ((word lo).ult l) = 0)))) = 0)) = 0 := by
  refine (guard_bridge (xh := h) (xl := l) (hi := word hi) (lo := word lo)).trans ?_
  rw [coordCheck_to_nat,show (word hi).toNat = hi by decide,
    show (word lo).toNat = lo by decide]
  have split : hi * 2^256 + lo + 1 = pBase := by decide
  have small : lo < 2^256 := by decide
  omega

theorem coordinate_run {h l : U256} {upper lower : String}
    (hh : VEnv.get V upper = some h) (hl : VEnv.get V lower = some l)
    (bound : h.toNat * 2^256 + l.toNat < pBase) :
    ExecStmt (Dialect c gas) funs V s (coordinate upper lower) V s .normal := by
  have hu : EvalExpr (Dialect c gas) funs V s (yvar upper) (.vals [h] s) := Step.var hh
  have hd : EvalExpr (Dialect c gas) funs V s (yvar lower) (.vals [l] s) := Step.var hl
  have a : EvalExpr (Dialect c gas) funs V s (yop .lt [yvar upper, ylit hi])
      (.vals [b2w (h.ult (word hi))] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ hi)) hu) rfl
  have b : EvalExpr (Dialect c gas) funs V s (yop .eq [yvar upper, ylit hi])
      (.vals [b2w (h = word hi)] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ hi)) hu) rfl
  have d : EvalExpr (Dialect c gas) funs V s (yop .gt [yvar lower, ylit lo])
      (.vals [b2w ((word lo).ult l)] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ lo)) hd) rfl
  let z := b2w (decide (b2w ((word lo).ult l) = 0))
  have e : EvalExpr (Dialect c gas) funs V s
      (yop .iszero [yop .gt [yvar lower, ylit lo]]) (.vals [z] s) :=
    Step.builtinOk (Step.argsCons Step.argsNil d) rfl
  let p := yop .and [yop .eq [yvar upper, ylit hi],yop .iszero [yop .gt [yvar lower, ylit lo]]]
  have g : EvalExpr (Dialect c gas) funs V s p (.vals [b2w (h = word hi) &&& z] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil e) b) rfl
  have o : EvalExpr (Dialect c gas) funs V s (yop .or [yop .lt [yvar upper, ylit hi],p])
      (.vals [b2w (h.ult (word hi)) ||| (b2w (h = word hi) &&& z)] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil g) a) rfl
  refine Step.ifFalse (Step.builtinOk (Step.argsCons Step.argsNil o) ?_) (coordinate_ok bound)
  rfl

theorem shift_run {h : U256} (hh : VEnv.get V x = some h) (hhi : h.toNat < 2^128) :
    ExecStmt (Dialect c gas) funs V s (yif (yop .shr [ylit 128,yvar x]) panic) V s .normal := by
  refine Step.ifFalse (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (Step.var hh))
    (number_eval _ _ _ 128)) ?_) ((ushr128_eq_zero_iff h).mpr hhi)
  rfl

theorem mask_run {h : U256} (hh : VEnv.get V x = some h) (hhi : h.toNat < 2^128) :
    EvalExpr (Dialect c gas) funs V s
      (yop .and [yvar x,ylit 0xffffffffffffffffffffffffffffffff]) (.vals [h] s) := by
  have e : EvalExpr (Dialect c gas) funs V s
      (yop .and [yvar x,ylit 0xffffffffffffffffffffffffffffffff])
      (.vals [h &&& BitVec.ofNat 256 (2^128-1)] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
      (number_eval _ _ _ 0xffffffffffffffffffffffffffffffff)) (Step.var hh)) rfl
  rwa [and_mask128_eq_self h hhi] at e

#assert_axioms coordinate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms coordinate_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms shift_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms mask_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
