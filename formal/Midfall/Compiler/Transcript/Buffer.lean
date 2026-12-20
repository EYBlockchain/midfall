import Midfall.Compiler.Transcript.Spared
import Midfall.Compiler.Opening.Powers

/-! The live bytes of the rolling Yul buffer equal the entire native
transcript state before and after every read and squeeze. -/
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


structure Buffer (tm n : Nat) (mem : Ram) (t : Transcript) : Prop where
  hash : t.hash = keccak256
  state : bytes mem tm n = t.state

variable {g1 : G} {z : FrR}

theorem fr_input (z : FrR) : wordToBytesBE (frWord z) = frToInputBE z := by
  rw [wordToBytesBE,frWord_toNat (by decide : r < 2^256)]
  rfl

theorem Buffer.store (h : Buffer tm n mem t) (hd : tm+n ≤ dst) (w : U256) :
    Buffer tm n (storeWord mem dst w) t :=
  ⟨h.hash,(store_outside (.inl hd)).trans h.state⟩

theorem Buffer.copy (h : Buffer tm n mem t) (hd : tm+n ≤ dst) (p m : Nat) (cd : Bytes) :
    Buffer tm n (copyInto mem dst p m cd.data.toList) t :=
  ⟨h.hash,(copy_outside (.inl hd)).trans h.state⟩

theorem Buffer.point (h : Buffer tm n mem t)
    (he : (tmRead (hashableG1 codec)).run t = .ok (g1,u))
    (hb : bytesTake cd p 128 = some (codec.toEip g1)) :
    Buffer tm (n+128) (copyInto mem (tm+n) p 128 cd.data.toList) u := by
  obtain ⟨hh,ha,_⟩ := (Pass.single he).absorbed
  refine ⟨hh.trans h.hash,?_⟩
  rw [append_copy _ _ _ hb,h.state,ha]
  rfl

theorem Buffer.scalar (h : Buffer tm n mem t)
    (he : (tmRead (hashableFr (p := r))).run t = .ok (z,u))
    (hb : cdWord cd p = frWord z) :
    Buffer tm (n+32) (storeWord mem (tm+n) (cdWord cd p)) u := by
  obtain ⟨hh,ha,_⟩ := (Pass.single he).absorbed
  refine ⟨hh.trans h.hash,?_⟩
  rw [append_word,hb,fr_input,h.state,ha]
  rfl

theorem Buffer.squeeze (h : Buffer tm n mem t)
    (he : (tmSqueezeChallenge (p := r)).run t = .ok (z,u))
    (hd : tm+32 ≤ dst) :
    Buffer tm 32 (roll mem tm n dst) u ∧ loadWord (roll mem tm n dst) dst = frWord z := by
  obtain ⟨hh,ha,hz,_⟩ := squeeze_facts he
  have hx : digest mem tm n = t.hash t.state := by
    rw [h.hash,← h.state]
    rfl
  refine ⟨⟨hh.trans h.hash,?_⟩,?_⟩
  · rw [roll_buffer hd,hx,ha]
  · rw [roll_word,hx,digest_word,hz,ha,bytesToWordBE_wordToBytesBE]

theorem Buffer.cut (h : Buffer tm n mem t)
    (he : (tmSqueezeChallenge (p := r)).run t = .ok (z,u))
    (hd : tm+32 ≤ dst) (hs : tm+32 ≤ q) (ha : Away dst 32 q 32) (pos : Nat) :
    let a := roll mem tm n dst
    let b := storeWord a dst (loadWord a dst &&& Opening.mask)
    let m := storeWord b q (word pos)
    Buffer tm 32 m u ∧ loadWord m dst = frWord (truncate 255 z) ∧ loadWord m q = word pos := by
  obtain ⟨hu,hw⟩ := h.squeeze he hd
  refine ⟨(hu.store hd _).store hs _,?_,loadWord_storeWord_same _ _ _⟩
  rw [loadWord_storeWord_disjoint _ _ _ _ ha,loadWord_storeWord_same,hw,Opening.truncate_word]

#assert_axioms fr_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Buffer.point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Buffer.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Buffer.squeeze [propext, Classical.choice, Quot.sound] native []
#assert_axioms Buffer.cut [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
