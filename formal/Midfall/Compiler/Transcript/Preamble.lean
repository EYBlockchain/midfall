import Midfall.Compiler.Transcript.Simulation

/-! The preamble absorbs the VK digest, the identity commitment, the
public-column length as a field element and every public input in order. -/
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


theorem zeros :
    natToBytesBE 0 128 =
    wordToBytesBE 0 ++ (wordToBytesBE 0 ++ (wordToBytesBE 0 ++ wordToBytesBE 0)) := by
  rw [show (128 : Nat) = 96+32 from rfl,natToBytesBE_zero_add,
    show (96 : Nat) = 64+32 from rfl,natToBytesBE_zero_add,
    show (64 : Nat) = 32+32 from rfl,natToBytesBE_zero_add]
  rfl

theorem start_bytes (cd : Bytes) (mem : Ram) (tm p n : Nat) :
    bytes (applyAll cd mem (startWords tm p n)) tm 192 =
      wordToBytesBE (loadWord mem p) ++ natToBytesBE 0 128 ++ wordToBytesBE (word n) := by
  simp only [applyAll,startWords,List.foldl_cons,List.foldl_nil,write,Val.value,Atom.value]
  rw [append_word _ tm 160,append_word _ tm 128,append_word _ tm 96,append_word _ tm 64,
    append_word _ tm 32,store_word,zeros]
  simp only [ByteArray.append_assoc]

theorem public_bytes {ps : List Nat} {zs : List FrR}
    (hw : ps.map (cdWord cd) = zs.map frWord) (mem : Ram) (tm n : Nat) :
    bytes (applyAll cd mem (publicWords (tm+n) ps)) tm (n+32*zs.length) =
      absorb hashableFr (bytes mem tm n) zs := by
  induction ps generalizing mem n zs with
  | nil =>
    cases zs
    · simp [publicWords,applyAll,absorb]
    contradiction
  | cons p ps ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      simp only [List.map_cons,List.cons.injEq] at hw
      rw [publicWords,List.length_cons,show n+32*(zs.length+1) = n+32+32*zs.length by omega,
        Nat.add_assoc tm n 32]
      change bytes (applyAll cd (storeWord mem (tm+n) (cdWord cd p))
        (publicWords (tm+(n+32)) ps)) tm (n+32+32*zs.length) = _
      rw [ih hw.2,append_word,hw.1,fr_input]
      rfl

variable [Group G] [PrimeOrderWith G r]

theorem preamble_bytes {ps : List Nat} {inst : Array FrR} (ht : t.state = Bytes.empty)
    (hd : loadWord mem p = frWord vk.transcriptRepr) (hc : codec.toEip 1 = natToBytesBE 0 128)
    (hw : ps.map (cdWord cd) = inst.toList.map frWord)
    (hn : inst.size < r) (tm : Nat) :
    bytes (applyAll cd mem (preamble tm p inst.size ps)) tm (192 + 32*inst.size) =
      (boot codec vk inst t).state := by
  rw [preamble,apply_append,apply_append]
  change bytes (applyAll cd (applyAll cd mem (startWords tm p inst.size))
    (publicWords (tm+192) ps)) tm (192+32*inst.size) = _
  have hp := public_bytes hw (applyAll cd mem (startWords tm p inst.size)) tm 192
  rw [Array.length_toList,start_bytes,hd,fr_input,← hc] at hp
  have count : word inst.size = frWord (inst.size : FrR) := by
    rw [frWord,ZMod.val_natCast,Nat.mod_eq_of_lt hn]
    rfl
  rw [hp,count,fr_input]
  change _ = absorb hashableFr
    (((t.state ++ frToInputBE vk.transcriptRepr) ++ codec.toEip 1) ++
      frToInputBE (inst.size : FrR)) inst.toList
  rw [ht,bytesEmpty_append]

#assert_axioms start_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms public_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms preamble_bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
