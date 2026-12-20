import Midfall.Compiler.Accumulator.KeyGuard

/-! Load the exact deployed VK bytes, then validate all six scalar metadata
words from the actual header. The accumulator fields follow the plan's
encoding and can each be nonzero. Arbitrary caller locals survive. -/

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

open Solidity (copied_constant copied_touch)
open Midfall.LoweringV3.PcsRows (venv_set_eq_self)

theorem payload_value {x : U256} {n : Nat} (h : x.toNat = n) : x = word n := by
  rw [← h]
  simp [word]

theorem copy_step (h : KeyFacts R extra) (hv : V.get "vk" = some addr) (d : Deployed R.pv addr s) :
    ExecStmt (Dialect c g) funs V s (vkS2 R.consts)
      V (copied R.pv s) .normal := by
  have hvk : EvalExpr (Dialect c g) funs V s (vkVk0 R.consts) (.vals [addr] s) := by
    rw [vkVk0_var R]; exact Step.var hv
  have hd := site_eval funs s V (h.params.lookup (expectedConsts_lookup_vkWindow _ _).1)
  have hn := site_eval funs s V (h.params.lookup (expectedConsts_lookup_payload _ _ h.arm))
  have hf := h.layout.2.2.2
  have fit : LoweringV3.cAddr R.pv.memory.vkMptr < 2^256 := by change ptrAddr _ < _; omega
  refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons
    (Step.argsCons (Step.argsCons Step.argsNil hn) (number_eval _ _ _ 1)) hd) hvk) ?_)
  have h1 : (word (LoweringV3.cAddr R.pv.memory.vkMptr)).toNat = ptrAddr R.pv.memory.vkMptr :=
    Nat.mod_eq_of_lt fit
  have h2 : (word R.pv.vk.len).toNat = R.pv.vk.len := Nat.mod_eq_of_lt (by omega)
  simp [builtinWithExternal, stepOp, h1, h2, d.1, copied, show (word 1).toNat = 1 by rfl]

theorem header_word (h : KeyFacts R extra) (hon : V.get "success" = some 1) (slot : String) (i n : Nat)
    (hi : i ≤ 10)
    (hl : R.consts.lookup slot = some (cAddr (Ptr.add R.pv.memory.vkMptr i)))
    (hw : LoweringV3.payloadWord R.pv i = word n) :
    ExecStmt (Dialect c g) funs V (copied R.pv s)
      (vkHdr slot n R.consts vkSucc) V (copied R.pv s) .normal := by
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
  have hd := vk_step_hdr (funs := funs) (V := V) (st := copied R.pv s)
    R slot i n hon hl hf (by rw [h.address, copied_constant s R.pv i ht]; exact hw)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf, ha, copied_touch s R.pv h.layout.2.2.2 i hwlen] at hd
  rw [show (1 : U256) &&& 1 = 1 by decide,venv_set_eq_self hon] at hd
  exact hd

theorem header_exec (h : KeyFacts R extra) (hv : V.get "vk" = some addr)
    (hon : V.get "success" = some 1) (d : Deployed R.pv addr s) :
    ExecStmts (Dialect c g) funs V s (keyHeader R) V
      (copied R.pv s) .normal := by
  have hacc :
      ((LoweringV3.payloadWord R.pv vkHeaderTemplateSlotsDefault.hasAccumulator).toNat,
       (LoweringV3.payloadWord R.pv vkHeaderTemplateSlotsDefault.accOffset).toNat,
       (LoweringV3.payloadWord R.pv vkHeaderTemplateSlotsDefault.numAccLimbs).toNat,
       (LoweringV3.payloadWord R.pv vkHeaderTemplateSlotsDefault.numAccLimbBits).toNat) =
      (R.pv.expectedHasAccumulatorWord,R.pv.expectedAccOffset,
       R.pv.expectedNumAccLimbs,R.pv.expectedNumAccLimbBits) := h.payload.accWords
  have ha := congrArg Prod.fst hacc
  have ho := congrArg (fun x => x.2.1) hacc
  have hl := congrArg (fun x => x.2.2.1) hacc
  have hb := congrArg (fun x => x.2.2.2) hacc
  have hh := h.layout.1
  have hstep := header_word funs s h hon
  refine Step.seqCons (guard_size funs s h hv d) (Step.seqCons (copy_step funs s h hv d) ?_)
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.numInstances _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_numInstances _ _ hh)) ?_) ?_
  · rw [h.layout.2.1]; exact h.payload.numInstances
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.k _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_k _ _ hh)) ?_) ?_
  · rw [h.payload.k, h.k]; rfl
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.hasAccumulator _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_hasAccumulator _ _ hh))
      (payload_value ha)) ?_
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.accOffset _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_accOffset _ _ hh))
      (payload_value ho)) ?_
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.numAccLimbs _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_numAccLimbs _ _ hh))
      (payload_value hl)) ?_
  refine Step.seqCons (hstep _ vkHeaderTemplateSlotsDefault.numAccLimbBits _ (by decide)
    (h.params.lookup (expectedConsts_lookup_hdr_numAccLimbBits _ _ hh))
      (payload_value hb)) ?_
  exact Step.seqCons (vk_step_gate R "ERR_VK_MISMATCH" hon) Step.seqNil


#assert_axioms copy_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms header_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms header_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

