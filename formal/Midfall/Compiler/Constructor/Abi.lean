import Midfall.Compiler.Constructor.Smoke

/-!
Constructor ABI for a nonpayable single address. The input here is
the raw argument byte string appended to the init code, with no
selector. The pinned constructor convention reserves one immutable
word after the ordinary Solidity prefix. It copies the whole tail
before the scratch guard, so long suffixes can trigger that guard.

This defines source entry, not execution of a solc-generated decoder.
The memory lemmas connect it to the exact EVM loads used by the probe.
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

variable {W : ExecEnv} {args suffix src : Bytes} {addr : U256}


open Midfall.LoweringV3.VkWindow (readBytes_copyInto_window readBytes_copyInto_disjoint)

def decode (args : Bytes) : Option U256 :=
  if 32 ≤ args.size ∧ (cdWord args 0).toNat < 2^160 then some (cdWord args 0)
  else none

def allocation (args : Bytes) := 160 + 32*((args.size+31)/32)

def entry (W : ExecEnv) (args : Bytes) : EvmState :=
  let s := Solidity.fresh W Bytes.empty
  let m := storeWord (fun _ => 0) 64 (word (allocation args))
  {touchMemory s 160 args.size with
    memory := copyInto m 160 0 args.size args.data.toList}

theorem decoded (h : decode args = some addr) :
    32 ≤ args.size ∧ (cdWord args 0).toNat < 2^160 ∧ cdWord args 0 = addr := by
  unfold decode at h
  split at h
  · rename_i he
    exact ⟨he.1,he.2,Option.some.inj h⟩
  · cases h

theorem short_or_dirty : decode args = none ↔
    args.size < 32 ∨ 2^160 ≤ (cdWord args 0).toNat := by
  rw [decode]
  split
  · exact iff_of_false (fun e => by cases e) (by omega)
  · exact iff_of_true rfl (by omega)

theorem word_at_head (addr : U256) (suffix : Bytes) :
    cdWord (wordToBytesBE addr ++ suffix) 0 = addr := by
  rw [cdWord_eq_bytesToNatBE_of_take (by
    rw [ByteArray.size_append,wordToBytesBE_size]; omega),
    Lowering.bytesTake_append_left (by rw [wordToBytesBE_size]),
    bytesTake_whole_of_size (wordToBytesBE_size addr),Option.getD_some,
    wordToBytesBE,bytesToNatBE_natToBytesBE,Midfall.pow_256_32,Nat.mod_eq_of_lt addr.isLt]
  simp

theorem decode_suffix (addr : U256) (suffix : Bytes) :
    decode (wordToBytesBE addr ++ suffix) =
      if addr.toNat < 2^160 then some addr else none := by
  rw [decode,word_at_head,ByteArray.size_append,wordToBytesBE_size]
  simp

theorem decode_iff : decode args = some addr ↔
    addr.toNat < 2^160 ∧ ∃ suffix : Bytes, args = wordToBytesBE addr ++ suffix := by
  constructor
  · intro h
    obtain ⟨hlen,haddr,rfl⟩ := decoded h
    refine ⟨haddr,(bytesTake args 32 (args.size-32)).getD Bytes.empty,?_⟩
    have hs := LoweringV3.bytesTake_split args 0 32 (args.size-32) (by omega)
    rw [show 32 + (args.size-32) = args.size by omega,bytesTake_whole_size] at hs
    have hh := bytesTake_some_of_le (cd := args) (i := 0) (n := 32) (by omega)
    have hw := bytesTake_size hh
    have hb := bytesToNatBE_lt_pow (ByteArray.mk (args.data.extract 0 (0+32)))
    rw [hw,Midfall.pow_256_32] at hb
    rw [wordToBytesBE,cdWord_eq_bytesToNatBE_of_take (by omega),hh,Option.getD_some,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt hb,natToBytesBE_bytesToNatBE_of_size hw]
    rw [hh,Option.getD_some] at hs
    exact Option.some.inj hs
  · rintro ⟨ha,suffix,rfl⟩
    rw [decode_suffix,ite_eq_left ha]

theorem canonical (ha : addr.toNat < 2^160) : decode (wordToBytesBE addr) = some addr :=
  decode_iff.mpr ⟨ha, ByteArray.empty, ByteArray.append_empty.symm⟩

theorem pointer (W : ExecEnv) (args : Bytes) :
    loadWord (entry W args).memory 64 = word (allocation args) := by
  unfold entry
  dsimp only
  rw [LoweringV3.loadWord_eq_wordFrom_readBytes,
    readBytes_copyInto_disjoint _ _ _ _ _ _ _ (Or.inr (by decide)),
    ← LoweringV3.loadWord_eq_wordFrom_readBytes, Yul.Word.loadWord_storeWord_same]

theorem address_load (h : decode args = some addr) (W : ExecEnv) :
    loadWord (entry W args).memory 160 = addr := by
  obtain ⟨hlen,_,rfl⟩ := decoded h
  have hb := bytesTake_some_of_le (cd := args) (i := 0) (n := 32) (by omega)
  have he : bytesAt (entry W args) 160 32 = ByteArray.mk (args.data.extract 0 (0+32)) := by
    unfold bytesAt entry
    dsimp only
    rw [readBytes_copyInto_window _ _ _ _ _ _ _ (le_refl _) (by omega)
         (by rw [Array.length_toList,ByteArray.size_data];omega)]
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [Array.toList_extract,List.extract]
  rw [cdWord_eq_bytesToNatBE_of_take (by omega),hb,Option.getD_some,← he]
  unfold bytesAt
  rw [LoweringV3.PcsRows.bytesToNatBE_readBytes_32]
  simp

theorem entry_ready (W : ExecEnv) (h : allocation args < 2^64) :
    Ready (entry W args) ↔ args.size ≤ 3936 := by
  rw [Ready,pointer,word_nat (by omega)]
  unfold allocation scratch
  omega

theorem canonical_ready (W : ExecEnv) (addr : U256) : Ready (entry W (wordToBytesBE addr)) := by
  rw [entry_ready W (by rw [allocation,wordToBytesBE_size];decide),wordToBytesBE_size]
  decide

#assert_axioms decode_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms address_load [propext, Classical.choice, Quot.sound] native []
#assert_axioms entry_ready [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
