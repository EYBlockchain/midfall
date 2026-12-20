import Midfall.Compiler.Constructor.Memory

/-!
Evaluate constructor assertions with the EVM's right-to-left argument
order. Reads still expand memory. All observations are on the resulting
machine state, so a failed precompile can leave arbitrary return bytes.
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


namespace Test

def eval (m : Nat → UInt8) : Test → U256
  | .lit n => word n
  | .read i => loadWord m (word (scratch + i.getD 0)).toNat
  | .eq a b => b2w (a.eval m = b.eval m)
  | .band a b => a.eval m &&& b.eval m
  | .bor a b => a.eval m ||| b.eval m
  | .iszero a => b2w (a.eval m = 0)
  | .twiceMod a => word (((a.eval m).toNat * 2) % r)

def after : Test → EvmState → EvmState
  | .lit _, s => s
  | .read i, s => touchMemory s (word (scratch+i.getD 0)).toNat 32
  | .eq a b, s | .band a b, s | .bor a b, s => a.after (b.after s)
  | .iszero a, s | .twiceMod a, s => a.after s

theorem unchanged (a : Test) (s : EvmState) :
    Frame s (a.after s) ∧ (a.after s).memory = s.memory := by
  induction a generalizing s with
  | lit _ | read _ => exact ⟨⟨WorldEq.refl _,rfl,rfl⟩,rfl⟩
  | eq a b ha hb | band a b ha hb | bor a b ha hb =>
    obtain ⟨fa,ma⟩ := ha (b.after s)
    obtain ⟨fb,mb⟩ := hb s
    exact ⟨fb.trans fa,ma.trans mb⟩
  | iszero _ ha | twiceMod _ ha => exact ha s

theorem run (h : Bound V) (f : FunEnv (Dialect c g)) (s : EvmState) (a : Test) :
    EvalExpr (Dialect c g) f V s a.emit (.vals [a.eval s.memory] (a.after s)) := by
  induction a generalizing s with
  | lit n => exact number_eval _ _ _ n
  | read i => exact Step.builtinOk (Step.argsCons Step.argsNil (addr_eval h i)) rfl
  | eq a b ha hb | band a b ha hb | bor a b ha hb =>
    have he := ha (b.after s)
    rw [(b.unchanged s).2] at he
    exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (hb s)) he) rfl
  | iszero a ha => exact Step.builtinOk (Step.argsCons Step.argsNil (ha s)) rfl
  | twiceMod a ha =>
    exact Step.builtinOk (Step.argsCons
      (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ r)) (number_eval _ _ _ 2))
      (ha s)) rfl

end Test

def reverted (s : EvmState) : EvmState :=
  { touchMemory s 0 0 with halted := some (.revert,[]) }

theorem reject_run (s : EvmState) :
    ExecStmt (Dialect c g) f V s (.block reject) V (reverted s) .halt := by
  refine Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore])
  exact Step.seqStop (Step.exprStmtHalt (Step.builtinHalt
    (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ 0))
      (number_eval _ _ _ 0)) rfl)) (by decide)

theorem if_pass {e : Expr} {w : U256} (he : EvalExpr (Dialect c g) f V s e (.vals [w] t))
    (hw : w = 0) : ExecStmt (Dialect c g) f V s (.cond e reject) V t .normal :=
  Step.ifFalse he hw

theorem if_fail {e : Expr} {w : U256} (he : EvalExpr (Dialect c g) f V s e (.vals [w] t))
    (hw : w ≠ 0) : ExecStmt (Dialect c g) f V s (.cond e reject) V (reverted t) .halt :=
  Step.ifTrue he hw (reject_run t)

#assert_axioms Test.run [propext, Quot.sound] native []
#assert_axioms if_fail [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
