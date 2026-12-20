import Midfall.Compiler.Constructor.Test
import Midfall.Compiler.Entry

/-!
The scratch-pointer guard and concrete MCOPY known-answer test.
The guard's failure executes the actual four-byte error body.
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


def locals (c : ExternalCalls) (g : ExternalGas) : VEnv (Dialect c g) :=
  [("scratch",word scratch)]

def allLocals (c : ExternalCalls) (g : ExternalGas) (l : Layout) : VEnv (Dialect c g) :=
  ("msm_scratch",word l.wide) :: locals c g

theorem bound : Bound (locals c g) := rfl

theorem bound_all : Bound (allLocals c g l) := rfl

def mismatch := Test.iszero (.eq (.read (some 32)) (.lit 0x1234))

theorem mismatch_zero (h : Span s (scratch+32) [0x1234]) : mismatch.eval s.memory = 0 := by
  change b2w (b2w (loadWord s.memory (scratch+32) = word 0x1234) = 0) = 0
  rw [h.read (by decide)]
  decide

theorem run_first (f : FunEnv (Dialect c g)) (h : (loadWord s.memory 64).toNat ≤ scratch) :
    ∃ t, ExecStmts (Dialect c g) f [] s first (locals c g) t .normal ∧ Frame s t := by
  let s₀ := touchMemory s 64 32
  let s₁ := store s₀ scratch 0x1234
  have h0 := pfxMemWord_zero_of_le scratch (by decide) h
  have h1 : Wrote s₀ s₁ scratch [0x1234] := store_wrote _ _ (by decide)
  obtain ⟨s₂,h2,h3⟩ := run_copy (f := f) bound (src := none) (off := 32) (n := 32)
    h1.span (by decide) (by decide) (by decide) rfl
  have ht := if_pass (mismatch.run bound f s₂) (mismatch_zero h3.span)
  have h4 : Frame s s₀ := ⟨WorldEq.refl _,rfl,rfl⟩
  refine ⟨_,?_,h4.trans (h1.toFrame.trans (h3.toFrame.trans (mismatch.unchanged s₂).1))⟩
  refine Step.seqCons (Step.ifFalse (pfxMemEv scratch).ev h0) ?_
  refine Step.seqCons (V1 := locals c g)
    (Step.letVal (vars := ["scratch"]) (number_eval _ _ _ scratch) rfl) ?_
  refine Step.seqCons (run_store (p := scratch) (addr_eval bound none)
    (number_eval _ _ _ 0x1234) (by decide)) ?_
  exact Step.seqCons (Sequence.singleton h2) (Sequence.cons ht)

theorem reject_first (f : FunEnv (Dialect c g)) (h : scratch < (loadWord s.memory 64).toNat) :
    ExecStmts (Dialect c g) f [] s first []
      (Solidity.reject (touchMemory s 64 32) 0xc9888d23) .halt := by
  have hn : pfxMemWord s.memory scratch ≠ 0 :=
    mt (pfxMemWord_eq_zero s.memory scratch (by decide)).mp (Nat.not_le_of_gt h)
  exact Step.seqStop (Step.ifTrue (pfxMemEv scratch).ev hn
    (Solidity.error_body f _ _ _)) (by decide)

#assert_axioms run_first [propext, Classical.choice, Quot.sound] native []
#assert_axioms reject_first [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
