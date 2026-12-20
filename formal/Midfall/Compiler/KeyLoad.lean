import Midfall.Compiler.Execution
import Midfall.LoweringV3.VkClean

/-! Load from the actual deployed image. The result covers every word,
including coordinates and quotient constants, and the exact active-memory
mark. In particular the inactive INVALID prefix is never copied. -/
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


def Deployed (pv : PlanView) (addr : U256) (s : EvmState) : Prop :=
  s.env.extCodeOf addr = pv.vk.runtimeBytes.data.toList ∧
  s.env.keccakOf = fun bs => keccak256 (ByteArray.mk bs.toArray)

def copied (pv : PlanView) (s : EvmState) : EvmState :=
  let dst := ptrAddr pv.memory.vkMptr
  { touchMemory s dst pv.vk.len with
    memory := copyInto s.memory dst 1 pv.vk.len pv.vk.runtimeBytes.data.toList }

theorem copied_bytes (pv : PlanView) :
    bytesAt (copied pv s) (ptrAddr pv.memory.vkMptr) pv.vk.len = pv.vk.bytes := by
  have h := bytesAt_copyInto_window s (ptrAddr pv.memory.vkMptr) 1 pv.vk.len
    (ptrAddr pv.memory.vkMptr) pv.vk.len pv.vk.runtimeBytes.data.toList (le_refl _) (le_refl _)
    (by rw [runtimeBytes_length, Nat.sub_self]; omega)
  rw [Nat.sub_self, Nat.add_zero, runtimeBytes_drop_one_take, bytes_mk_toList] at h
  exact h

theorem copied_word (pv : PlanView) (i : Nat) (h : i < (Source.Key.words pv.vk).length) :
    loadWord (copied pv s).memory (ptrAddr pv.memory.vkMptr + 32 * i) =
      (Source.Key.words pv.vk).getD i 0 := by
  let dst := ptrAddr pv.memory.vkMptr
  have hwin : dst ≤ dst + 32*i ∧ dst + 32*i + 32 ≤ dst + pv.vk.len := by
    rw [← Source.Key.word_count]; omega
  change loadWord (copyInto s.memory dst 1 pv.vk.len pv.vk.runtimeBytes.data.toList) _ = _
  rw [Midfall.Yul.Word.loadWord_copyInto _ _ _ _ _ _ hwin,
    Nat.add_sub_cancel_left, runtimeBytes_toList, wordFrom_drop,
    Nat.add_comm 1, List.drop_succ_cons, ← wordFrom_drop]
  exact wordFrom_foldl_chunks _ i h

theorem copied_constant (pv : PlanView) (i : Nat) (h : i < pv.vk.constants.length) :
    loadWord (copied pv s).memory (ptrAddr pv.memory.vkMptr + 32 * i) =
      LoweringV3.payloadWord pv i := by
  rw [copied_word s pv i (by simp only [Source.Key.words, List.length_append, List.length_map]; omega),
    Source.Key.words, List.append_assoc, getD_map_append _ _ _ h]
  rfl

theorem copied_touch (pv : PlanView) (hf : ptrAddr pv.memory.vkMptr + pv.vk.len < 2^256)
    (i : Nat) (hi : 32 * i + 32 ≤ pv.vk.len) :
    touchMemory (copied pv s) (ptrAddr pv.memory.vkMptr + 32*i) 32 = copied pv s := by
  have h := s.activeWords.isLt
  have hn : pv.vk.len ≠ 0 := by omega
  have ha : (copied pv s).activeWords.toNat =
      max s.activeWords.toNat ((ptrAddr pv.memory.vkMptr + pv.vk.len - 1) / 32 + 1) := by
    simp only [copied, touchMemory, activeWordsAfter, ite_eq_right hn, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    exact max_lt h (by omega)
  have hx : activeWordsAfter (copied pv s).activeWords.toNat (ptrAddr pv.memory.vkMptr + 32*i) 32 =
      (copied pv s).activeWords.toNat := by
    rw [activeWordsAfter, ite_eq_right (by decide), ha]
    apply max_eq_left
    exact le_trans (by omega) (le_max_right _ _)
  unfold touchMemory
  simp only [hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

structure LoadFacts (R : Render r G₁ G₂ Gₜ) (extra : Table) : Prop where
  params : Parameters R.pv R.model extra
  layout : KeyLayout R.pv R.model R.cfg.numInstances
  payload : LoweringV3.PayloadAgrees R
  noAcc : R.cfg.accumulator = none
  k : R.vk.domain.k = R.pv.k

theorem Certified.load [DecidableEq G₂] (hc : Certified gi m art) : LoadFacts (renderOf gi art.output) art.extra :=
  ⟨hc.constants, hc.positions, hc.common.key, hc.common.shape.noAcc, hc.common.env.domainN.2⟩

theorem LoadFacts.arm (h : LoadFacts R extra) : vkCodehashArm R.model :=
  Option.isSome_iff_exists.mp h.params.2.2.2.2.1

theorem LoadFacts.address (h : LoadFacts R extra) (i : Nat) :
    ptrAddr (Ptr.add R.pv.memory.vkMptr i) = ptrAddr R.pv.memory.vkMptr + 32*i :=
  ptrAddr_ptr_add_of_integer _ _ ⟨_, h.layout.2.2.1⟩

theorem site_eval (V : VEnv (Bridge.Dialect c g)) {cs : Table} {x : String} {n : Nat}
    (hx : cs.lookup x = some n) :
    EvalExpr (Bridge.Dialect c g) funs V s (vkSite x cs) (.vals [word n] s) := by
  rw [vkSite, hx]
  exact number_eval _ _ _ _

theorem guard_size (h : LoadFacts R extra) (addr : U256) (d : Deployed R.pv addr s) :
    ExecStmt (Bridge.Dialect c g) funs (startLocals addr) s (vkS1 R.consts)
      (startLocals addr) s .normal := by
  let V : VEnv (Bridge.Dialect c g) := startLocals addr
  have hvk : EvalExpr (Bridge.Dialect c g) funs V s (vkVk0 R.consts) (.vals [addr] s) := by
    rw [vkVk0_var R]; exact Step.var rfl
  have hs : EvalExpr (Bridge.Dialect c g) funs V s (.builtin Op.extcodesize [vkVk0 R.consts])
      (.vals [word R.pv.vk.runtimeBytes.size] s) := by
    refine Step.builtinOk (Step.argsCons Step.argsNil hvk) ?_
    have hsize : R.pv.vk.runtimeBytes.data.toList.length = R.pv.vk.runtimeBytes.size :=
      Array.size_eq_length_toList
    simp only [builtinWithExternal, stepOp, rd1, d.1, hsize]
    rfl
  have hh : EvalExpr (Bridge.Dialect c g) funs V s (.builtin Op.extcodehash [vkVk0 R.consts])
      (.vals [word (keccak256 R.pv.vk.runtimeBytes).toNat] s) := by
    have hx : projectedCodeHash s.env s.env.balanceOf addr = keccak256 R.pv.vk.runtimeBytes := by
      rw [projectedCodeHash_eq_keccak _ _ (by rw [d.1, runtimeBytes_length]; omega), d.2, d.1]
    refine Step.builtinOk (Step.argsCons Step.argsNil hvk) ?_
    simp [builtinWithExternal, stepOp, rd1, hx, word]
  have h1 := site_eval funs s V (h.params.lookup
    (expectedConsts_lookup_EXPECTED_VK_LENGTH _ _ h.arm))
  have h2 := site_eval funs s V (h.params.lookup
    (expectedConsts_lookup_EXPECTED_VK_CODEHASH_WORD _ _ h.arm))
  refine Step.ifFalse (D := Bridge.Dialect c g) (cv := 0) (Step.builtinOk (Step.argsCons Step.argsNil
    (Step.builtinOk (D := Bridge.Dialect c g) (rets := [1]) (st2 := s)
      (Step.argsCons (Step.argsCons Step.argsNil
        (Step.builtinOk (D := Bridge.Dialect c g) (rets := [1]) (st2 := s)
          (Step.argsCons (Step.argsCons Step.argsNil h2) hh) ?_))
        (Step.builtinOk (D := Bridge.Dialect c g) (rets := [1]) (st2 := s)
          (Step.argsCons (Step.argsCons Step.argsNil h1) hs) ?_)) ?_)) ?_) rfl
  all_goals simp [builtinWithExternal, stepOp, bin, un, b2w]

theorem copy_step (h : LoadFacts R extra) (addr : U256) (d : Deployed R.pv addr s) :
    ExecStmt (Bridge.Dialect c g) funs (startLocals addr) s (vkS2 R.consts)
      (startLocals addr) (copied R.pv s) .normal := by
  let V : VEnv (Bridge.Dialect c g) := startLocals addr
  have hvk : EvalExpr (Bridge.Dialect c g) funs V s (vkVk0 R.consts) (.vals [addr] s) := by
    rw [vkVk0_var R]; exact Step.var rfl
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

#assert_axioms copied_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms copied_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms copied_constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms copied_touch [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms copy_step [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
