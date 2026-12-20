import Midfall.Compiler.Constructor.Probe

/-!
Run every success, size and content guard in order. The failure
theorem accepts arbitrary call relations and gives an actual halt.
It covers a failed positive probe, unexpected success of a negative
probe and any output length or value rejected by the source.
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


namespace Probe

variable {a : Probe} {resp : CallResponse} {k : Test}

theorem positive_iff (pos : a.test = some k) (hr : resp.returndata.length < 2^256) :
    a.Passed t resp ↔ resp.success = true ∧ resp.returndata.length = a.size ∧
      k.eval t.memory = 0 := by
  simp only [Passed,pos]
  have h : word resp.returndata.length = word a.size ↔ resp.returndata.length = a.size :=
    ⟨fun he => by rw [←word_nat hr,he,word_nat a.size_lt],congrArg word⟩
  rw [h]

theorem negative_iff (neg : a.test = none) :
    a.Passed t resp ↔ resp.success = false := by simp [Passed,neg]

theorem pass (f : FunEnv (Dialect c g)) (hl : l.Fits) (h : Bound V)
    (hs : a.Sourced l V) (hc : c.Call (a.request l s) s resp)
    (ok : a.Passed (a.reply l s resp) resp) :
    ExecStmts (Dialect c g) f V s (a.code l) V (a.after (a.reply l s resp)) .normal := by
  have he := eval_call f hl h hs hc
  have hh := a.eval_size f V (a.reply l s resp)
  cases ht : a.test with
  | none =>
    simp only [code,after,ht]
    have hn := (negative_iff ht).mp ok
    exact Sequence.cons (if_pass he (by simp [CallResponse.flag,hn]))
  | some k =>
    simp only [code,after,ht]
    simp only [Passed,ht] at ok
    obtain ⟨flag,len,val⟩ := ok
    refine Step.seqCons (if_pass (eval_iszero he) ?_) ?_
    · simp [CallResponse.flag,flag,b2w]
    refine Step.seqCons (if_pass hh ?_) (Sequence.cons (if_pass (k.run h f _) val))
    change b2w (b2w (word resp.returndata.length = word a.size) = 0) = 0
    rw [len]
    simp [b2w]

theorem fail (f : FunEnv (Dialect c g)) (hl : l.Fits) (h : Bound V)
    (hs : a.Sourced l V) (hc : c.Call (a.request l s) s resp)
    (bad : ¬ a.Passed (a.reply l s resp) resp) :
    ∃ u, ExecStmts (Dialect c g) f V s (a.code l) V (reverted u) .halt ∧ Frame s u := by
  have he := eval_call f hl h hs hc
  have hh := a.eval_size f V (a.reply l s resp)
  have hf := a.reply_frame l s resp
  cases ht : a.test with
  | none =>
    simp only [code,ht]
    have hn : resp.success ≠ false := mt (negative_iff ht).mpr bad
    exact ⟨_,Sequence.cons (if_fail he (by simp [CallResponse.flag,hn])),hf⟩
  | some k =>
    simp only [code,ht]
    simp only [Passed,ht] at bad
    by_cases flag : resp.success = true
    · have h₁ := if_pass (eval_iszero he) (by simp [CallResponse.flag,flag,b2w])
      by_cases len : word resp.returndata.length = word a.size
      · have h₂ := if_pass hh (by
          change b2w (b2w (word resp.returndata.length = word a.size) = 0) = 0
          rw [len]
          simp [b2w])
        have h₃ := if_fail (k.run h f (a.reply l s resp)) (fun hv => bad ⟨flag,len,hv⟩)
        exact ⟨_,Step.seqCons h₁ (Step.seqCons h₂ (Sequence.cons h₃)),
          hf.trans (k.unchanged _).1⟩
      · have h₂ := if_fail hh (by
          change b2w (b2w (word resp.returndata.length = word a.size) = 0) ≠ 0
          simp [len,b2w])
        exact ⟨_,Step.seqCons h₁ (Step.seqStop h₂ (by decide)),hf⟩
    · have h₁ := if_fail (eval_iszero he) (by simp [CallResponse.flag,flag,b2w])
      exact ⟨_,Step.seqStop h₁ (by decide),hf⟩

#assert_axioms pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms positive_iff [propext, Classical.choice, Quot.sound] native []

end Probe

end Midfall.CheckedGenerator.Constructor
