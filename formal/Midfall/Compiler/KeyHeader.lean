import Midfall.Compiler.KeyLoad

/-! Execution of the six in-memory key header comparisons, up to the
three calldata checks. No hypothesis about a native verification result. -/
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


variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

def header (R : Render r G₁ G₂ Gₜ) : Body :=
  [ vkS1 R.consts, vkS2 R.consts,
    vkHdr "NUM_INSTANCES_MPTR" R.pv.numInstances R.consts vkSucc,
    vkHdr "K_MPTR" R.pv.k R.consts vkSucc,
    vkHdr "HAS_ACCUMULATOR_MPTR" 0 R.consts vkSucc,
    vkHdr "ACC_OFFSET_MPTR" 0 R.consts vkSucc,
    vkHdr "NUM_ACC_LIMBS_MPTR" 0 R.consts vkSucc,
    vkHdr "NUM_ACC_LIMB_BITS_MPTR" 0 R.consts vkSucc,
    vkS9 R.consts ]

def checks (R : Render r G₁ G₂ Gₜ) : Body :=
  [vkS10 R.consts R.pv.proofLayout.proofLen, vkS11 R.consts R.pv.numInstances,
    vkS12 R.consts R.pv.numInstances, vkS13 R.consts]

theorem LoadFacts.slice (h : LoadFacts R extra) :
    R.slice .vkLoading = [.block (header R ++ checks R)] := by
  have hpv : R.pv = planViewOf R.plan R.model none := by
    show planViewOf R.plan R.model R.cfg.accumulator = _
    rw [h.noAcc]
  have hacc : R.pv.hasAccumulator = false := by rw [hpv]; rfl
  show Inline.inlineContractConstants R.consts (GenAst.emitPartial R.pv .vkLoading) = _
  rw [GenAst.emitPartial, GenAst.emitVkLoading, hacc, vk_slice_raw, vkBody, vkSucc0_var R]
  unfold header checks
  rw [hpv]
  rfl

theorem header_word (h : LoadFacts R extra) (addr : U256) (slot : String) (i n : Nat)
    (hi : i ≤ 10)
    (hl : R.consts.lookup slot = some (cAddr (Ptr.add R.pv.memory.vkMptr i)))
    (hw : LoweringV3.payloadWord R.pv i = word n) :
    ExecStmt (Bridge.Dialect c g) funs (startLocals addr) (copied R.pv s)
      (vkHdr slot n R.consts vkSucc) (startLocals addr) (copied R.pv s) .normal := by
  have hk := h.payload.constantsLength
  have ht : i < R.pv.vk.constants.length := by omega
  have hwlen : 32*i + 32 ≤ R.pv.vk.len := by
    change _ ≤ R.pv.vk.constants.length * 32 + _
    omega
  have ha : cAddr (Ptr.add R.pv.memory.vkMptr i) = ptrAddr R.pv.memory.vkMptr + 32*i :=
    h.address i
  have hf : cAddr (Ptr.add R.pv.memory.vkMptr i) < 2^256 := by
    have hb := h.layout.2.2.2
    rw [ha]; omega
  have hd := vk_step_hdr (funs := funs) (V := startLocals addr) (st := copied R.pv s)
    R slot i n rfl hl hf (by rw [h.address, copied_constant s R.pv i ht]; exact hw)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, ha, copied_touch s R.pv h.layout.2.2.2 i hwlen] at hd
  rw [show (1 : U256) &&& 1 = 1 by decide] at hd
  exact hd

theorem header_exec (h : LoadFacts R extra) (addr : U256) (d : Deployed R.pv addr s) :
    ExecStmts (Bridge.Dialect c g) funs (startLocals addr) s (header R) (startLocals addr)
      (copied R.pv s) .normal := by
  have hacc := h.payload.accWords
  rw [h.noAcc] at hacc
  simp only [accWordsOfEncoding, Prod.mk.injEq] at hacc
  have hh := h.layout.1
  have hstep := header_word funs s h addr
  refine Step.seqCons (guard_size funs s h addr d) (Step.seqCons (copy_step funs s h addr d) ?_)
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.numInstances _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_numInstances _ _ hh)) ?_) ?_
  · rw [h.layout.2.1]; exact h.payload.numInstances
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.k _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_k _ _ hh)) ?_) ?_
  · rw [h.payload.k, h.k]; rfl
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.hasAccumulator _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_hasAccumulator _ _ hh))
      (BitVec.eq_of_toNat_eq hacc.1)) ?_
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.accOffset _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_accOffset _ _ hh))
      (BitVec.eq_of_toNat_eq hacc.2.1)) ?_
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.numAccLimbs _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_numAccLimbs _ _ hh))
      (BitVec.eq_of_toNat_eq hacc.2.2.1)) ?_
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.numAccLimbBits _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_numAccLimbBits _ _ hh))
      (BitVec.eq_of_toNat_eq hacc.2.2.2)) ?_
  exact Step.seqCons (vk_step_gate R "ERR_VK_MISMATCH" rfl) Step.seqNil

#assert_axioms LoadFacts.slice [propext, Classical.choice, Quot.sound] native []
#assert_axioms header_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms header_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
