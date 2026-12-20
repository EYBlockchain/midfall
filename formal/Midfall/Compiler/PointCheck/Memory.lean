import Midfall.Compiler.PointCheck.Program
import Midfall.LoweringV3.VkWindow

/-!
The validation block may use exactly the first 160 bytes at VK_MPTR.
Its high-water mark is absorbed by the following key load, so only the
return buffer differs after that load. In particular the low Solidity
scratch area and the free-memory pointer are never touched.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.Yul (PairingProduct bytesAppend g1Of? g1PointMsmValid g1MsmPairs? g1MsmValidInput
  g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)

open Midfall.LoweringV3.ModexpGeneral (readBytes_append readBytes_storeWord_disjoint)
open Midfall.LoweringV3.PcsRows (readBytes_storeWord_32)
open Midfall.LoweringV3.VkWindow (readBytes_copyInto_window)

structure Frame (dst : Nat) (s t : EvmState) : Prop where
  state : t = {s with memory := t.memory, activeWords := t.activeWords, returndata := t.returndata}
  memory : Opening.Outside s t dst 160
  active : ∀ n, 160 ≤ n → activeWordsAfter t.activeWords.toNat dst n =
      activeWordsAfter s.activeWords.toNat dst n

variable {s t u : EvmState} {dst p n : Nat} {b cd : Bytes}

theorem Frame.refl (dst : Nat) (s : EvmState) : Frame dst s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.trans (h : Frame dst s t) (k : Frame dst t u) : Frame dst s u := by
  refine ⟨?_, fun q hq => (k.memory q hq).trans (h.memory q hq),
    fun n hn => (k.active n hn).trans (h.active n hn)⟩
  rw [k.state, h.state]

theorem Frame.env (h : Frame dst s t) : t.env = s.env := by rw [h.state]

theorem Frame.halted (h : Frame dst s t) : t.halted = s.halted := by rw [h.state]

theorem Frame.world (h : Frame dst s t) : Yul.Bridge.WorldEq s t := by
  rw [h.state]
  simp [Yul.Bridge.WorldEq]

theorem Frame.word (h : Frame dst s t) (hp : p+32 ≤ dst ∨ dst+160 ≤ p) :
    loadWord t.memory p = loadWord s.memory p :=
  Yul.Word.loadWord_congr _ _ _ fun i hi => h.memory (p+i) (by omega)

theorem Frame.bytes (h : Frame dst s t) (hp : p+n ≤ dst ∨ dst+160 ≤ p) :
    bytesAt t p n = bytesAt s p n := h.memory.bytes hp

theorem Frame.overwrite (h : Frame dst s t) (hn : 160 ≤ n) (q : Nat) (bs : List UInt8) :
    copyInto t.memory dst q n bs = copyInto s.memory dst q n bs := by
  funext i
  by_cases hi : dst ≤ i ∧ i < dst + n
  · rw [copyInto, copyInto, ite_eq_left hi, ite_eq_left hi]
  · rw [copyInto, copyInto, ite_eq_right hi, ite_eq_right hi]
    exact h.memory i (by omega)

theorem Frame.erased (h : Frame dst s t) (hn : 160 ≤ n) (q : Nat) (bs : List UInt8) :
    {touchMemory t dst n with memory := copyInto t.memory dst q n bs} =
    {touchMemory s dst n with memory := copyInto s.memory dst q n bs, returndata := t.returndata} := by
  rw [h.overwrite hn]
  unfold touchMemory
  rw [h.active n hn, h.state]

theorem touch_inside (s : EvmState) (hd : dst+160 ≤ 2^256) (hp : p+n ≤ dst+160) :
    Frame dst s (touchMemory s p n) := by
  refine ⟨rfl, fun _ _ => rfl, ?_⟩
  intro m hm
  change activeWordsAfter (BitVec.ofNat 256 (activeWordsAfter s.activeWords.toNat p n)).toNat
      dst m = _
  have small : activeWordsAfter s.activeWords.toNat p n < 2^256 := by
    have := s.activeWords.isLt
    unfold activeWordsAfter
    simp only [Nat.max_def]
    split_ifs <;> omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  simp only [activeWordsAfter, Nat.max_def]
  split_ifs <;> omega

def copied (s : EvmState) (dst p : Nat) : EvmState :=
  {touchMemory s dst 128 with memory := copyInto s.memory dst p 128 s.env.calldata}

def prepared (s : EvmState) (dst p : Nat) : EvmState :=
  let t := copied s dst p
  {touchMemory t (dst+128) 32 with memory := storeWord t.memory (dst+128) 0}

theorem prepared_frame (s : EvmState) (p : Nat) (hd : dst+160 ≤ 2^256) :
    Frame dst s (prepared s dst p) := by
  have h₁ : Frame dst s (copied s dst p) := by
    refine ⟨rfl, ?_, (touch_inside s hd (p := dst) (n := 128) (by omega)).active⟩
    intro i hi
    exact ite_eq_right (by omega)
  refine h₁.trans ⟨rfl, ?_, (touch_inside (copied s dst p) hd
    (p := dst+128) (n := 32) (by omega)).active⟩
  intro i hi
  exact ite_eq_right (by omega)

theorem static_frame (s : EvmState) (resp : CallResponse) (hd : dst+160 ≤ 2^256) :
    Frame dst s (finishCall .staticcall s resp dst 160 0 0) := by
  have h := (touch_inside s hd (p := dst) (n := 160) (le_refl _)).trans
    (touch_inside _ hd (p := 0) (n := 0) (by omega))
  simp only [finishCall, ne_eq, not_true_eq_false, and_false, ite_false]
  refine ⟨rfl, ?_, h.active⟩
  intro i _
  simp [copyReturn]

theorem prepared_input (hc : s.env.calldata = cd.data.toList)
    (hb : bytesTake cd p 128 = some b) (dst : Nat) :
    bytesAt (prepared s dst p) dst 160 = bytesAppend b (Yul.bytesNatBE 0 32) := by
  have hl : p+128 ≤ cd.size := bytesTake_bound hb
  rw [bytesTake_some_of_le hl] at hb
  obtain rfl := Option.some.inj hb
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [bytesAt, bytesAppend, List.toList_toArray, Array.toList_append,
    Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]
  change readBytes (storeWord (copyInto s.memory dst p 128 s.env.calldata)
    (dst+128) 0) dst (128+32) = _
  rw [readBytes_append _ dst 128 32, readBytes_storeWord_disjoint _ _ _ _ _ (Or.inl (le_refl _)),
    readBytes_storeWord_32, hc,
    readBytes_copyInto_window _ dst p 128 dst 128 _ (le_refl _) (le_refl _)
      (by rw [Nat.sub_self, Nat.add_zero, Array.length_toList, ByteArray.size_data]; exact hl),
    Nat.sub_self, Nat.add_zero]
  rfl

theorem prepared_valid (hc : s.env.calldata = cd.data.toList)
    (hp : p+128 ≤ cd.size) (dst : Nat) :
    g1MsmValidInput (bytesAt (prepared s dst p) dst 160) = true ↔ ValidAt cd p := by
  have hb := bytesTake_some_of_le hp
  rw [prepared_input hc hb, singleton_valid _ _ (bytesTake_size hb) (bytesNatBE_size _ _)]
  simp only [ValidAt, hb, Option.some.injEq, exists_eq_left']
  rfl

#assert_axioms Frame.erased [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepared_frame [propext, Quot.sound] native []
#assert_axioms static_frame [propext, Quot.sound] native []
#assert_axioms prepared_valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
