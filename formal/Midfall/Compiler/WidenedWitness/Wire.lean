import Midfall.Compiler.Backend.Alignment
import Midfall.Compiler.Decider.Wire

/-!
A certificate for both wire formats of a proof. It suffices to exhibit
messages, their placement and the exact two byte streams. Compression,
instance order, selector, offsets and widths are checked independently of
the final result of the native verification.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.WidenedWitness

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance wireG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance wireG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.Lowering Midfall.LoweringV3

abbrev Message := Msg (Fr r) G₁z

def compressed : Message → Bytes
  | .fr s => frToRepr s
  | .g1 q => g1CodecC.toCompressed q

def wire (ms : List Message) : List UInt8 :=
  ms.flatMap fun m => (compressed m).data.toList

def payload (ms : List Message) : List UInt8 :=
  ms.flatMap fun m => (msgContractBytes g1CodecC m).data.toList

def header (n : Nat) : List UInt8 :=
  (bytesFromNats (bytesToNats fnSigVerifyProof ++ toU256BeBytes 64
    ++ toU256BeBytes (96 + n) ++ toU256BeBytes n)).data.toList

def instances (u : Array (Fr r)) : List UInt8 :=
  let ws := u.toList.map frWord
  (bytesFromNats (toU256BeBytes ws.length ++
    ws.flatMap fun w => toU256BeBytes w.toNat)).data.toList

def call (ms : List Message) (u : Array (Fr r)) : List UInt8 :=
  let body := payload ms
  header body.length ++ body ++ instances u

private theorem fold_bytes (ms : List Message) (f : Message → Bytes) (acc : Bytes) :
    (ms.foldl (fun a m => a ++ f m) acc).data.toList =
      acc.data.toList ++ ms.flatMap (fun m => (f m).data.toList) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    rw [List.foldl_cons, ih, ByteArray.data_append, Array.toList_append,
      List.append_assoc, List.flatMap_cons]

theorem calldata (ms : List Message) (u : Array (Fr r)) :
    (Midfall.Lowering.calldataOf g1CodecC ms (u.toList.map frWord)).data.toList =
      call ms u := by
  have hs : (encodeContractProof g1CodecC ms).data.toList = payload ms := by
    unfold encodeContractProof payload
    rw [fold_bytes]
    rfl
  have hn : (encodeContractProof g1CodecC ms).size = (payload ms).length := by
    rw [← hs, Array.length_toList, ByteArray.size_data]
  unfold Midfall.Lowering.calldataOf encodeCalldataRaw Generator.encodeCalldata
  dsimp only
  rw [bytesFromNats_append, bytesFromNats_append _ (bytesToNats (encodeContractProof g1CodecC ms)),
    bytesFromNats_bytesToNats]
  simp only [ByteArray.data_append, Array.toList_append, hs, hn]
  rfl

variable {gi : Backend.Input} {out : CertOut} {π cd : Bytes} {u : Array (Fr r)}
  {ms : List Message} {plan : RepackedProofLayoutPlan}

/-- The proof bytes are precisely a sequence of width-tagged native messages. -/
theorem decode (hc : gi.E.g1 = g1CodecC) (hπ : π.data.toList = wire ms)
    (hslots : ms.map Msg.slot = plan.slots) :
    decodeWire (p := r) plan gi.E.g1 π = some ms := by
  let record := fun m : Message => (slotWidth (Msg.slot m), compressed m)
  have read : ∀ m, logDispatch gi.E (record m) = some m := by
    intro m
    cases m <;>
      simp [logDispatch,record,Msg.slot,compressed,slotWidth,hashableG1_width,
        hashableFr_width,g1CompressedWidth,frOfRepr_frToRepr (by decide : r ≤ 2 ^ 256),
        hc,Backend.compressed]
  have allRead : ∀ xs : List Message, (xs.map record).mapM (logDispatch gi.E) = some xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons m xs ih =>
      rw [List.map_cons,List.mapM_cons,read,ih]
      rfl
  refine decodeWire_of_logSized gi.E plan π (ms.map record) ms (allRead ms) ?_ ?_ hslots
  · intro rec hrec
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hrec
    cases m with
    | fr s => exact frToRepr_size s
    | g1 q => exact Backend.codec.compressedWidth q
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [List.foldl_map, hπ]
    exact (fold_bytes ms compressed Bytes.empty).symm

/-- The schedule can be certified directly on the input, before choosing
a quotient engine, evaluator, deployment pins or generated source. -/
structure Counts (gi : Backend.Input) (a b c : Nat) : Prop where
  commitments :
    parseTraceReadCount gi.vk + readAlgebraQuotientCount Features.solidity gi.vk = a
  evals : NativeSchedule.evalCount gi.vk = b
  points : NativeSchedule.pointSetCount? gi.vk = some c

def slots (a b c : Nat) : List WireSlot :=
  (RepackedProofLayoutPlan.mk [a] b c).slots

theorem Counts.layout {a b c : Nat} {l : ProofCalldataLayout} (h : Counts gi a b c)
    (hl : NativeSchedule.check gi.vk l = true) :
    (RepackedProofLayoutPlan.fromProofLayout l).slots = slots a b c := by
  have ok := (NativeSchedule.check_iff _ _).mp hl
  unfold slots RepackedProofLayoutPlan.slots
  rw [← ok.commitments,← ok.evals,← Option.some.inj (h.points.symm.trans ok.points),
    h.commitments, h.evals]
  simp [RepackedProofLayoutPlan.prefixG1Count]

structure Wire (π : Bytes) (u : Array (Fr r)) (cd : Bytes)
    (ms : List Message) (a b c : Nat) : Prop where
  shape : ms.map Msg.slot = slots a b c
  native : π.data.toList = wire ms
  raw : cd.data.toList = call ms u

theorem Wire.encoded {a b c : Nat} (h : Wire π u cd ms a b c)
    (hc : gi.E.g1 = g1CodecC) (hn : u.size = gi.cfg.numInstances)
    (hs : Counts gi a b c) (hl : NativeSchedule.check gi.vk out.out.plan.proofLayout = true) :
    Decider.Enc gi out π u = .ok cd := by
  refine (encoded_iff_wire (renderOf gi out) hn).mpr ⟨ms,
    decode hc h.native (h.shape.trans (hs.layout hl).symm), ?_⟩
  apply ByteArray.ext
  apply Array.toList_inj.mp
  change cd.data.toList =
    (Midfall.Lowering.calldataOf gi.E.g1 ms (u.toList.map frWord)).data.toList
  rw [hc,h.raw,calldata]

#assert_axioms calldata [propext, Classical.choice, Quot.sound] native []
#assert_axioms decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Counts.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Wire.encoded [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.WidenedWitness
