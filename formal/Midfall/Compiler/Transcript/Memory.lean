import Midfall.Compiler.Transcript.Row

/-! A word is absorbed in big-endian order. A point contributes the
entire canonical 128-byte slice. Reduction follows hashing. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

open Midfall.Generator.PlanNew (pn)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {t u v : Transcript}
  {p q tm n dst : Nat} {mem : Ram}

open Midfall.LoweringV3.ModexpGeneral (readBytes_append readBytes_storeWord_disjoint)
open Midfall.LoweringV3.VkWindow (readBytes_copyInto_window readBytes_copyInto_disjoint)
open Midfall.LoweringV3.PcsRows (readBytes_storeWord_32)
open Midfall.Yul.Word (loadWord_storeWord_same loadWord_storeWord_disjoint)
variable {w : U256} {m : Nat} {b : Bytes}


theorem append (mem : Ram) (a n m : Nat) :
    bytes mem a (n+m) = bytes mem a n ++ bytes mem (a+n) m := by
  unfold bytes
  rw [readBytes_append]
  apply ByteArray.ext
  simp

theorem store_word (mem : Ram) (p : Nat) (w : U256) :
    bytes (storeWord mem p w) p 32 = wordToBytesBE w := by
  rw [bytes,readBytes_storeWord_32,bytesNatBE_eq_natToBytesBE]
  simp [wordToBytesBE]

theorem store_outside (h : Away q n p 32) :
    bytes (storeWord mem p w) q n = bytes mem q n :=
  congrArg (fun bs : List UInt8 => ByteArray.mk bs.toArray)
    (readBytes_storeWord_disjoint mem p q n w h)

theorem append_word (mem : Ram) (tm n : Nat) (w : U256) :
    bytes (storeWord mem (tm+n) w) tm (n+32) = bytes mem tm n ++ wordToBytesBE w := by
  rw [append,store_outside (.inl le_rfl),store_word]

theorem copy_bytes (mem : Ram) (dst : Nat) (h : bytesTake cd p n = some b) :
    bytes (copyInto mem dst p n cd.data.toList) dst n = b := by
  have bound : p+n ≤ cd.data.toList.length := by
    rw [Array.length_toList]
    exact bytesTake_bound h
  rw [bytes,readBytes_copyInto_window _ _ _ _ _ _ _ le_rfl le_rfl (by omega),
    Nat.sub_self,Nat.add_zero]
  exact cdSlice_eq_of_bytesTake h

theorem copy_outside (h : Away q m dst n) :
    bytes (copyInto mem dst p n cd.data.toList) q m = bytes mem q m :=
  congrArg (fun bs : List UInt8 => ByteArray.mk bs.toArray)
    (readBytes_copyInto_disjoint mem dst p n q m _ h.symm)

theorem append_copy (mem : Ram) (tm n : Nat) (h : bytesTake cd p m = some b) :
    bytes (copyInto mem (tm+n) p m cd.data.toList) tm (n+m) = bytes mem tm n ++ b := by
  rw [append,copy_outside (.inl le_rfl),copy_bytes _ _ h]

theorem digest_word (w : U256) : w % word r = frWord (frOfDigest (p := r) w) := by
  rw [BitVec.toNat_eq,BitVec.toNat_umod,show (word r).toNat = r by decide,
    frWord_toNat (by decide : r < 2^256),frOfDigest,ZMod.val_natCast]

theorem roll_word (mem : Ram) (tm n dst : Nat) :
    loadWord (roll mem tm n dst) dst = digest mem tm n % word r :=
  loadWord_storeWord_same _ _ _

theorem roll_buffer (h : tm+32 ≤ dst) :
    bytes (roll mem tm n dst) tm 32 = wordToBytesBE (digest mem tm n) := by
  rw [roll,store_outside (.inl h),store_word]

#assert_axioms append_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms append_copy [propext, Classical.choice, Quot.sound] native []
#assert_axioms digest_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms roll_buffer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
