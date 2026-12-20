import Midfall.Compiler.PointCheck.Frame

/-!
One honest EIP-2537 G1MSM call on a nonempty sequence of interleaved
point and zero-scalar pairs succeeds exactly when every single call succeeds.
The input points may have invalid encodings. The proof uses the precompile
parser and the success flag returned by the Yul bridge.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck.BatchMSM

open Midfall Midfall.Lowering Midfall.Assumptions
open Midfall.Yul (PairingProduct bytesAppend bytesNatBE g1Of? g1PointMsmValid g1MsmPairs?
  g1MsmValidInput g1MsmRelation g1MsmFrame g1MsmGasPairs g1MsmOnePairGasScheduled)
open Midfall.Yul.Bridge (honestOf toYulReq)
open YulSemantics.EVM

def pair (p : Bytes) : Bytes := bytesAppend p (bytesNatBE 0 32)

def frame (points : List Bytes) : Bytes :=
  g1MsmFrame (points.map fun p => (p, bytesNatBE 0 32))

theorem pair_size {p : Bytes} (hp : p.size = 128) : (pair p).size = 160 := by
  rw [pair, append_eq, ByteArray.size_append, hp, bytesNatBE_size]

theorem frame_cons (p : Bytes) (ps : List Bytes) :
    frame (p :: ps) = pair p ++ frame ps := by
  induction ps using List.reverseRecOn with
  | nil =>
    change bytesAppend Bytes.empty (pair p) = pair p ++ ByteArray.empty
    rw [append_eq, show Bytes.empty = ByteArray.empty by rfl, ByteArray.empty_append,
      ByteArray.append_empty]
  | append_singleton ps q ih =>
    have snoc (xs : List Bytes) : frame (xs ++ [q]) = frame xs ++ pair q := by
      rw [frame, List.map_append, g1MsmFrame, List.foldl_append, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil, append_eq]
      rfl
    rw [← List.cons_append, snoc, snoc ps, ih, ByteArray.append_assoc]

theorem frame_data (points : List Bytes) :
    (frame points).data.toList =
      points.flatMap fun p => p.data.toList ++ (bytesNatBE 0 32).data.toList := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    rw [frame_cons, pair, append_eq, ByteArray.data_append, ByteArray.data_append,
      Array.toList_append, Array.toList_append, ih, List.flatMap_cons]

variable {points : List Bytes}

theorem frame_size (hs : ∀ p ∈ points, p.size = 128) :
    (frame points).size = 160 * points.length := by
  induction points with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hs
    rw [frame_cons, ByteArray.size_append, pair_size hs.1, ih hs.2, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

private def accepted (parsed : Option (List ((Nat × Nat) × Nat))) : Prop :=
  (match parsed with
   | none => false
   | some ps => ps.all (fun pr => g1PointMsmValid pr.1)) = true

/-- The parser scans the suffix after the previously consumed pairs.
Its accumulator contains exactly the points that still need validation
alongside the unread suffix. -/
private theorem scan (hs : ∀ p ∈ points, p.size = 128)
    (pre : Bytes) (acc : List ((Nat × Nat) × Nat)) :
    accepted (g1MsmPairs?.go (pre ++ frame points) pre.size points.length acc) ↔
      (∀ a ∈ acc, g1PointMsmValid a.1 = true) ∧ ∀ p ∈ points, Valid p := by
  induction points generalizing pre acc with
  | nil => simp [g1MsmPairs?.go, accepted]
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hs
    have left : bytesTake (pre ++ (pair p ++ frame ps)) pre.size Yul.g1Bytes = some p := by
      rw [Lowering.bytesTake_append_right le_rfl, Nat.sub_self, pair, append_eq,
        ByteArray.append_assoc, Lowering.bytesTake_append_left (by rw [hs.1]; decide)]
      exact bytesTake_whole_of_size hs.1
    have right : bytesTake (pre ++ (pair p ++ frame ps)) (pre.size + Yul.g1Bytes)
        Yul.frBytes = some (bytesNatBE 0 32) := by
      rw [Lowering.bytesTake_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left,
        pair, append_eq, ByteArray.append_assoc,
        Lowering.bytesTake_append_right (by rw [hs.1]; decide), hs.1,
        show Yul.g1Bytes - 128 = 0 by rfl,
        Lowering.bytesTake_append_left (by rw [bytesNatBE_size]; decide)]
      exact bytesTake_whole_of_size (bytesNatBE_size ..)
    rw [List.length_cons, frame_cons, g1MsmPairs?.go, left, right]
    dsimp only
    cases h : g1Of? p with
    | none => simp [accepted, Valid, h]
    | some pt =>
      have advance : pre.size + Yul.g1MsmPairBytes = (pre ++ pair p).size := by
        rw [ByteArray.size_append, pair_size hs.1]
        rfl
      dsimp only
      rw [← ByteArray.append_assoc, advance, ih hs.2]
      simp only [List.forall_mem_cons, Valid, h, Option.some.injEq, exists_eq_left']
      exact and_assoc.trans and_left_comm

theorem frame_valid (hne : points ≠ []) (hs : ∀ p ∈ points, p.size = 128) :
    g1MsmValidInput (frame points) = true ↔ ∀ b ∈ points, Valid b := by
  have hn := List.length_pos_iff.mpr hne
  have hsize := frame_size hs
  have hcheck : ¬ ((frame points).size == 0 ||
      (frame points).size % Yul.g1MsmPairBytes != 0) = true := by
    rw [hsize, show Yul.g1MsmPairBytes = 160 by rfl, Nat.mul_mod_right]
    simp [hn.ne']
  have aux (b : Bytes) : g1MsmValidInput b = true ↔ accepted (g1MsmPairs? b) := by
    unfold g1MsmValidInput accepted
    cases g1MsmPairs? b <;> rfl
  rw [aux]
  rw [g1MsmPairs?, ite_eq_right hcheck, hsize, show Yul.g1MsmPairBytes = 160 by rfl,
    Nat.mul_div_cancel_left _ (by decide : 0 < 160)]
  simpa only [ByteArray.empty_append, ByteArray.size_empty, List.not_mem_nil, false_implies,
    forall_const, true_and] using scan hs ByteArray.empty []

def request (gas : U256) (b : Bytes) : CallRequest :=
  { kind := .staticcall, gas, target := g1MsmRelation.address, value := 0, input := b.data.toList }

/-- The actual success bit of the bridge response. The MSM address always
resolves to an honest relation, including for rejected encodings. -/
def success (product : PairingProduct) (s : EvmState) (gas : U256) (b : Bytes) : Bool :=
  ((honestOf (Yul.honestRelations product) (request gas b) s).map
    CallResponse.success).getD false

theorem response (product : PairingProduct) (s : EvmState) (gas : U256) (b : Bytes) :
    (honestOf (Yul.honestRelations product) (request gas b) s).map
      CallResponse.success = some (g1MsmValidInput b) := by
  unfold honestOf
  rw [Opening.picks_msm product _ rfl]
  simp only [Yul.ExternalCallRelation.respond, toYulReq, request, bne_self_eq_false,
    Bool.false_or, Array.toArray_toList, Option.map_some]
  cases h : g1MsmValidInput b with
  | false =>
    have hv : g1MsmRelation.validInput b = false := h
    rw [hv]
    rfl
  | true =>
    obtain ⟨out, hout⟩ := valid_output h
    have hv : g1MsmRelation.validInput b = true := h
    have ho : g1MsmRelation.output b = some out := hout
    rw [hv, ho]
    rfl

theorem success_eq (product : PairingProduct) (s : EvmState) (gas : U256) (b : Bytes) :
    success product s gas b = g1MsmValidInput b := by
  rw [success, response]
  rfl

/-- Honest source calls assume sufficient resources. The bridge records
the gas word but does not model gas exhaustion. -/
theorem batch_success (product : PairingProduct) (s : EvmState) (batchGas oneGas : U256)
    (hne : points ≠ []) (hs : ∀ p ∈ points, p.size = 128) :
    success product s batchGas (frame points) =
      points.all (fun p => success product s oneGas (pair p)) := by
  apply Bool.eq_iff_iff.mpr
  rw [success_eq, frame_valid hne hs, List.all_eq_true]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [success_eq, pair, singleton_valid _ _ (hs p hp) (bytesNatBE_size ..)]
  rfl

theorem frame_gas (hs : ∀ p ∈ points, p.size = 128) :
    g1MsmRelation.gas (frame points) = g1MsmGasPairs points.length := by
  change g1MsmGasPairs ((frame points).size / 160) = _
  rw [frame_size hs, Nat.mul_div_cancel_left _ (by decide : 0 < 160)]

theorem pair_gas {p : Bytes} (hp : p.size = 128) :
    g1MsmRelation.gas (pair p) = g1MsmOnePairGasScheduled := by
  change g1MsmGasPairs ((pair p).size / 160) = _
  rw [pair_size hp]
  decide

/-- With the scheduled amounts the request gas words equal the model
prices and the success flags agree. This does not account for transaction
costs or prove that the EVM forwards the requested amounts. -/
theorem scheduled_success (product : PairingProduct) (s : EvmState)
    (hne : points ≠ []) (hs : ∀ p ∈ points, p.size = 128)
    (hfit : g1MsmGasPairs points.length < 2 ^ 256) :
    let batchGas := BitVec.ofNat 256 (g1MsmGasPairs points.length)
    let oneGas := BitVec.ofNat 256 g1MsmOnePairGasScheduled
    batchGas.toNat = g1MsmRelation.gas (frame points) ∧
    (∀ p ∈ points, oneGas.toNat = g1MsmRelation.gas (pair p)) ∧
    success product s batchGas (frame points) =
      points.all (fun p => success product s oneGas (pair p)) := by
  refine ⟨?_, ?_, batch_success product s _ _ hne hs⟩
  · rw [frame_gas hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  · intro p hp
    rw [pair_gas (hs p hp)]
    decide

/-- The current IVC layout supplies 34 points. These are the scheduled
precompile prices for the batch and for 34 separate requests. -/
theorem ivc_schedule :
    g1MsmGasPairs 34 = 254184 ∧ 34 * g1MsmOnePairGasScheduled = 408000 := by
  decide

#assert_axioms frame_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms batch_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms scheduled_success [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck.BatchMSM
