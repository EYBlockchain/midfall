import Midfall.Compiler.Envelope

/-! The envelope tested by native decoding is exactly what the program
checks at entry and again after loading the key, on a dispatched call.
All arithmetic bounds but call size follow from certification. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)

open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open YulSemantics (Expr Stmt)


open Midfall.Lowering.Stage
open Midfall.LoweringV3 (proofEnd_ge_four proofEnd_lt toNat_sub_four)

theorem word_eq {x : U256} {a : Nat} (h : a < 2^256) : word a = x ↔ x.toNat = a := by
  constructor
  · rintro rfl; exact Nat.mod_eq_of_lt h
  · intro he; rw [← he]; simp [word]

theorem word_add (a b : Nat) : word a + word b = word (a+b) := by
  exact (BitVec.ofNat_add ..).symm

theorem to_nat_iff {x y : U256} : x = y ↔ x.toNat = y.toNat :=
  ⟨fun h => congrArg BitVec.toNat h, BitVec.eq_of_toNat_eq⟩

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

theorem head_iff (hp : PfxFacts R) (cd : Bytes)
    (hs : bytesTake cd 0 4 = some fnSigVerifyProof) :
    pfxAbiWord cd.data.toList R.plan.proofLayout.proofEnd = 0 ↔
      abiHeadOk R.plan.proofLayout cd = true := by
  rw [pfxAbiWord_eq_zero, wordFrom_cdWord, wordFrom_cdWord, to_nat_iff,
    to_nat_iff (x := cdWord cd 0x24),
    toNat_sub_four _ (proofEnd_ge_four hp) (proofEnd_lt hp)]
  have h0 : (bytesTake cd 0 4 == some fnSigVerifyProof) = true := by rw [hs]; simp
  have h1 : (R.plan.proofLayout.proofCptr == abiVerifyProofProofCptr) = true := by rw [hp.lCptr]; simp
  have h2 : (R.plan.proofLayout.proofEnd ==
      R.plan.proofLayout.proofCptr + R.plan.proofLayout.proofLen) = true := by rw [hp.lEnd]; simp
  simp only [abiHeadOk, h0, h1, h2, Bool.and_eq_true, beq_iff_eq, true_and]
  rfl

theorem shape_iff (h : LoadFacts R extra) (hp : PfxFacts R) (cd : Bytes)
    (hs : bytesTake cd 0 4 = some fnSigVerifyProof) (hb : cd.size < 2^256) :
    (pfxAbiWord cd.data.toList R.plan.proofLayout.proofEnd = 0 ∧
      matchesSize R.pv cd.data.toList = true) ↔
      envelopeOk R.plan.proofLayout R.cfg.numInstances cd = true := by
  have ht := hp.cdBound
  have he := hp.lEnd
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

theorem load_open (h : LoadFacts R extra) (hw : WireFacts R) (addr : U256)
    (d : Deployed R.pv addr s) (hs : matchesSize R.pv s.env.calldata = true) :
    ExecStmts (Bridge.Dialect c g) funs (startLocals addr) s (R.slice .vkLoading)
      (startLocals addr) (copied R.pv s) .normal := by
  rw [h.slice]
  exact Sequence.cons (Sequence.scope (Sequence.append (header_exec _ _ h addr d)
    (checks_open _ _ h hw addr hs)) (by simp [YulSemantics.restore]))

theorem load_revert (h : LoadFacts R extra) (hw : WireFacts R) (hf : HasFail funs)
    (hp : PfxFacts R) (addr : U256) (d : Deployed R.pv addr s)
    (hs : matchesSize R.pv s.env.calldata = false) :
    ExecStmts (Bridge.Dialect c g) funs (startLocals addr) s (R.slice .vkLoading)
      (flag addr false) (reject (copied R.pv s) 0x1b99e37c) .halt := by
  rw [h.slice]
  exact Sequence.cons (Sequence.scope (Sequence.append (header_exec _ _ h addr d)
    (checks_revert _ _ h hw (hf.push rfl) hp addr hs)) rfl)

#assert_axioms head_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms shape_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms load_revert [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
