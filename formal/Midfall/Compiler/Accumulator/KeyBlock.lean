import Midfall.Compiler.Accumulator.Program
import Midfall.Compiler.Shape

/-! The VK-loading block, closed using the actual generated constants.
The accumulator guard follows this block at outer scope. Both the
accumulator fields and the quotient placement remain unconstrained. -/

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

structure KeyFacts (R : Render r G₁ G₂ Gₜ) (extra : Table) : Prop where
  params : Parameters R.pv R.model extra
  layout : KeyLayout R.pv R.model R.cfg.numInstances
  payload : LoweringV3.PayloadAgrees R
  k : R.vk.domain.k = R.pv.k
  wire : WireFacts R

theorem KeyFacts.arm (h : KeyFacts R extra) : vkCodehashArm R.model :=
  Option.isSome_iff_exists.mp h.params.2.2.2.2.1

theorem KeyFacts.address (h : KeyFacts R extra) (i : Nat) :
    ptrAddr (Ptr.add R.pv.memory.vkMptr i) = ptrAddr R.pv.memory.vkMptr + 32*i :=
  ptrAddr_ptr_add_of_integer _ _ ⟨_, h.layout.2.2.1⟩

theorem KeyFacts.errABI (h : KeyFacts R extra) :
    R.consts.lookup "ERR_BAD_CALLDATA_SHAPE" = some 0x1b99e37c :=
  h.params.lookup (expectedConsts_lookups_prefix R.pv R.model).2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem KeyFacts.errVK (h : KeyFacts R extra) :
    R.consts.lookup "ERR_VK_MISMATCH" = some 0xa447d73e := by
  apply h.params.lookup
  obtain ⟨_,hk⟩ := h.arm
  cases he : R.model.quotientExternal <;> cases hq : R.model.expectedQuotientCodehash <;>
    cases ha : R.model.expectedHasAccumulator <;>
      simp [LoweringV3.expectedConsts,hk,he,hq,ha,List.lookup]

def rawKey (pv : PlanView) : Body :=
  emitVkLoadingArms false pv.numInstances pv.k pv.expectedHasAccumulatorWord
    pv.expectedAccOffset pv.expectedNumAccLimbs pv.expectedNumAccLimbBits pv.proofLayout.proofLen

def keyBlock (R : Render r G₁ G₂ Gₜ) : Body :=
  Inline.inlineContractConstants R.consts (rawKey R.pv)

def keyHeader (R : Render r G₁ G₂ Gₜ) : Body :=
  [ vkS1 R.consts, vkS2 R.consts,
    vkHdr "NUM_INSTANCES_MPTR" R.pv.numInstances R.consts vkSucc,
    vkHdr "K_MPTR" R.pv.k R.consts vkSucc,
    vkHdr "HAS_ACCUMULATOR_MPTR" R.pv.expectedHasAccumulatorWord R.consts vkSucc,
    vkHdr "ACC_OFFSET_MPTR" R.pv.expectedAccOffset R.consts vkSucc,
    vkHdr "NUM_ACC_LIMBS_MPTR" R.pv.expectedNumAccLimbs R.consts vkSucc,
    vkHdr "NUM_ACC_LIMB_BITS_MPTR" R.pv.expectedNumAccLimbBits R.consts vkSucc,
    vkS9 R.consts ]

theorem key_block_eq (R : Render r G₁ G₂ Gₜ) :
    keyBlock R = [.block (keyHeader R ++ Solidity.checks R)] := by
  rw [keyBlock,rawKey,vk_slice_raw,vkBody,vkSucc0_var R]
  rfl

theorem key_slice (R : Render r G₁ G₂ Gₜ) : R.slice .vkLoading = keyBlock R ++
    (if R.cfg.accumulator.isSome then Inline.inlineContractConstants R.consts rawGuard else []) := by
  show Inline.inlineContractConstants R.consts (emitPartial R.pv .vkLoading) = _
  rw [emitPartial,emitVkLoading,show R.pv.hasAccumulator = R.cfg.accumulator.isSome from rfl]
  cases R.cfg.accumulator.isSome <;> rfl

theorem key_block_length (R : Render r G₁ G₂ Gₜ) : (keyBlock R).length = 1 := by
  rw [key_block_eq]
  rfl

#assert_axioms KeyFacts.errVK [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_block_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_slice [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_block_length [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

