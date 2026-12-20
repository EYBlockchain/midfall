import Midfall.Compiler.Shell
import Midfall.Compiler.DirectYul
import Midfall.LoweringV3.PcsRows
import Midfall.LoweringV3.VkWindow
import Midfall.Assumptions.Eip2537

/-! The memory image produced by the unaligned key-constructor writes.
The frame result includes the byte immediately preceding the payload. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Source.Key

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics YulSemantics.EVM
open Midfall.LoweringV3
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct (word num number_eval)

def words (vk : Halo2VerifyingKey) : List Word256 :=
  vk.constants.map (·.2) ++
  vk.fixedComms.flatMap (fun w => [w.xHi, w.xLo, w.yHi, w.yLo]) ++
  vk.permutationComms.flatMap (fun w => [w.xHi, w.xLo, w.yHi, w.yLo])

def bytes (ws : List Word256) : List UInt8 :=
  ws.flatMap fun w => (wordToBytesBE w).data.toList

theorem bytes_fold (ws : List Word256) (acc : Bytes) :
    (ws.foldl (fun (a : Bytes) (w : Word256) => a.append (wordToBytesBE w)) acc).data.toList =
      acc.data.toList ++ bytes ws := by
  induction ws generalizing acc with
  | nil => simp [bytes]
  | cons w ws ih =>
    rw [List.foldl_cons, ih, ByteArray.toList_data_append']
    simp only [bytes, List.flatMap_cons, List.append_assoc]

theorem image (vk : Halo2VerifyingKey) :
    vk.runtimeBytes.data.toList = 254 :: bytes (words vk) := by
  rw [VkWindow.runtimeBytes_toList, Halo2VerifyingKey.bytes, bytes_fold]
  rfl

theorem word_count (vk : Halo2VerifyingKey) : 32 * (words vk).length = vk.len := by
  have size (xs : List G1Words) :
      (xs.flatMap fun w => [w.xHi, w.xLo, w.yHi, w.yLo]).length = xs.length * 4 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [List.length_cons, List.length_nil]
      omega
  simp only [words, List.length_append, List.length_map, size, Halo2VerifyingKey.len]
  omega

def put (s : EvmState) (p : Nat) (v : Word256) : EvmState :=
  { touchMemory s p 32 with memory := storeWord s.memory p v }

def fill : List Word256 → Nat → EvmState → EvmState
  | [], _, s => s
  | w :: ws, p, s => fill ws (p + 32) (put s p w)

theorem earlier (ws : List Word256) (p q n : Nat) (s : EvmState) (h : q + n ≤ p) :
    readBytes (fill ws p s).memory q n = readBytes s.memory q n := by
  induction ws generalizing p s with
  | nil => rfl
  | cons w ws ih =>
    rw [fill, ih _ _ (by omega)]
    exact PcsRows.readBytes_storeWord_outside _ _ _ _ _ (Or.inr h)

theorem filled (ws : List Word256) (p : Nat) (s : EvmState) :
    readBytes (fill ws p s).memory p (32 * ws.length) = bytes ws := by
  induction ws generalizing p s with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, PcsRows.readBytes_append, fill,
      earlier _ _ _ _ _ (by omega), ih]
    change readBytes (storeWord s.memory p w) p 32 ++ bytes ws = _
    rw [PcsRows.readBytes_storeWord_32, Assumptions.bytesNatBE_eq_natToBytesBE]
    rfl

def mark (s : EvmState) (p : Nat) : EvmState :=
  { touchMemory s p 1 with memory := storeByte s.memory p (word 254) }

theorem returned (vk : Halo2VerifyingKey) (p : Nat) (s : EvmState) :
    readBytes (fill (words vk) (p+1) (mark s p)).memory p vk.runtimeLen =
      vk.runtimeBytes.data.toList := by
  rw [Halo2VerifyingKey.runtimeLen, vkRuntimePrefixLen, ← word_count, PcsRows.readBytes_append,
    earlier _ _ _ _ _ (by omega), filled, image]
  have h : readBytes (mark s p).memory p 1 = [254] := by
    change [storeByte s.memory p (word 254) (p+0)] = [254]
    simp only [Nat.add_zero, storeByte, ↓reduceIte]
    rfl
  rw [h]
  rfl

#assert_axioms image [propext, Classical.choice, Quot.sound] native []
#assert_axioms word_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms returned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Source.Key
