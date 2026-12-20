import Midfall.Compiler.Accumulator.KeyEnvelope

/-! The complete inlined key block. Execution leaves the enclosing scope
unchanged on success and exits immediately on an unauthorized key or
bad proof envelope. The envelope equivalence needs no placement premise. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2 Midfall.Lowering.GenAst
open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Expr Stmt Outcome)
open YulSemantics.EVM
open Direct (word num number_eval)
open Solidity (Parameters KeyLayout Deployed copied site_eval HasFail reject matchesSize)
open Source (Table Body)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Dialect c g)) (s : EvmState)
  {V : VEnv (Dialect c g)} {addr : U256}

open Midfall.Lowering.Stage
open Midfall.LoweringV3 (toNat_sub_four)
open Solidity (to_nat_iff word_eq word_add)

theorem head_iff (hp : WireFacts R) (cd : Bytes)
    (hs : bytesTake cd 0 4 = some fnSigVerifyProof) :
    pfxAbiWord cd.data.toList R.plan.proofLayout.proofEnd = 0 ↔
      abiHeadOk R.plan.proofLayout cd = true := by
  have hmin : 4 ≤ R.plan.proofLayout.proofEnd := by
    rw [hp.finish,hp.start]
    exact le_trans (show 4 ≤ abiVerifyProofProofCptr by decide) (Nat.le_add_right _ _)
  rw [pfxAbiWord_eq_zero, wordFrom_cdWord, wordFrom_cdWord, to_nat_iff,
    to_nat_iff (x := cdWord cd 0x24),
    toNat_sub_four _ hmin
      (by have := hp.total; omega)]
  have h0 : (bytesTake cd 0 4 == some fnSigVerifyProof) = true := by rw [hs]; simp
  have h1 : (R.plan.proofLayout.proofCptr == abiVerifyProofProofCptr) = true := by rw [hp.start]; simp
  have h2 : (R.plan.proofLayout.proofEnd ==
      R.plan.proofLayout.proofCptr + R.plan.proofLayout.proofLen) = true := by rw [hp.finish]; simp
  simp only [abiHeadOk, h0, h1, h2, Bool.and_eq_true, beq_iff_eq, true_and]
  rfl

theorem shape_iff (h : KeyFacts R extra) (cd : Bytes)
    (hs : bytesTake cd 0 4 = some fnSigVerifyProof) (hb : cd.size < 2^256) :
    (pfxAbiWord cd.data.toList R.plan.proofLayout.proofEnd = 0 ∧
      matchesSize R.pv cd.data.toList = true) ↔
      envelopeOk R.plan.proofLayout R.cfg.numInstances cd = true := by
  have hp := h.wire
  have ht := hp.total
  have he := hp.finish
  have hq : R.plan.proofLayout.proofLen < 2^256 := by omega
  have hn : R.cfg.numInstances < 2^256 := by omega
  have hsize : cd.data.toList.length = cd.size := Array.size_eq_length_toList
  rw [head_iff hp cd hs, matchesSize, h.layout.2.1, hsize, word_add, Nat.mul_comm _ 32]
  change (abiHeadOk _ _ = true ∧
    ((decide (word R.plan.proofLayout.proofLen = wordFrom cd.data.toList 68) &&
      decide (word R.cfg.numInstances = wordFrom cd.data.toList R.plan.proofLayout.proofEnd)) &&
      decide (word cd.size = word (R.plan.proofLayout.proofEnd + 32 + 32 * R.cfg.numInstances))) =
      true) ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq, wordFrom_cdWord, word_eq hq,
    word_eq hn, word_eq hb, envelopeOk, beq_iff_eq, and_assoc]
  rw [show (word (R.plan.proofLayout.proofEnd + 32 + 32 * R.cfg.numInstances)).toNat = _ from
    Nat.mod_eq_of_lt ht, eq_comm (a := R.plan.proofLayout.proofEnd + 32 + 32 * R.cfg.numInstances)]


theorem key_open (h : KeyFacts R extra) (hv : V.get "vk" = some addr)
    (hon : V.get "success" = some 1) (d : Deployed R.pv addr s)
    (hs : matchesSize R.pv s.env.calldata = true) :
    ExecStmts (Dialect c g) funs V s (keyBlock R) V (copied R.pv s) .normal := by
  rw [key_block_eq]
  exact Sequence.cons (Sequence.scope (Sequence.append (header_exec _ _ h hv hon d)
    (checks_open _ _ h hon hs)) (by simp [YulSemantics.restore]))

theorem key_revert (h : KeyFacts R extra) (hv : V.get "vk" = some addr)
    (hon : V.get "success" = some 1) (d : Deployed R.pv addr s)
    (hf : HasFail funs) (hs : matchesSize R.pv s.env.calldata = false) :
    ExecStmts (Dialect c g) funs V s (keyBlock R) (V.set "success" 0)
      (reject (copied R.pv s) 0x1b99e37c) .halt := by
  rw [key_block_eq]
  exact Sequence.cons (Sequence.scope (Sequence.append (header_exec _ _ h hv hon d)
    (checks_revert _ _ h hon (hf.push rfl) hs))
    (Midfall.LoweringV3.PcsRows.restore_set_same (D := Dialect c g)))

#assert_axioms head_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms shape_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_revert [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_unauthorized [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

