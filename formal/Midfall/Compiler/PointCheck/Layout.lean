import Midfall.Compiler.PointCheck.Frame

/-!
The checked point list follows the same wire slots as the strict calldata
decoder. A contiguous G1 prefix is followed by two singletons, separated
by the main and point-set scalar blocks. In particular a malformed last
opening cannot escape the check.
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

def plan (pv : PlanView) := RepackedProofLayoutPlan.fromProofLayout pv.proofLayout

def start (pv : PlanView) := pv.proofLayout.proofCptr
def stop (pv : PlanView) := start pv + (plan pv).prefixG1Count * 128
def fPos (pv : PlanView) := stop pv + (plan pv).numEvals * 32
def piPos (pv : PlanView) := fPos pv + 128 + (plan pv).numPointSets * 32
def limit (pv : PlanView) := piPos pv + 128

def scratch (pv : PlanView) := ptrAddr pv.memory.vkMptr

def Shape (pv : PlanView) : Prop :=
  start pv = abiVerifyProofProofCptr ∧
  stop pv = pv.proofLayout.evalCptr ∧
  fPos pv = pv.proofLayout.wCptr ∧ fPos pv = pv.proofLayout.fCom.start ∧
  piPos pv = pv.proofLayout.pi.start ∧ limit pv = pv.proofLayout.proofEnd ∧
  limit pv < 2^256 ∧
  128 ≤ scratch pv ∧ scratch pv + 160 ≤ 2^256 ∧ 160 ≤ pv.vk.len

instance (pv : PlanView) : Decidable (Shape pv) := by unfold Shape; infer_instance

def check (pv : PlanView) := decide (Shape pv)

theorem check_iff (pv : PlanView) : check pv = true ↔ Shape pv := by
  simp only [check, decide_eq_true_eq]

def consecutive : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p => p :: consecutive n (p+128)

def slotOffsets : List WireSlot → Nat → List Nat
  | [], _ => []
  | .g1 :: rest, p => p :: slotOffsets rest (p+128)
  | .fr :: rest, p => slotOffsets rest (p+32)

def offsets (pv : PlanView) : List Nat := slotOffsets (plan pv).slots (start pv)

def ValidAt (cd : Bytes) (p : Nat) : Prop :=
  ∃ b, bytesTake cd p 128 = some b ∧ Valid b

def All (cd : Bytes) (ps : List Nat) := ∀ p ∈ ps, ValidAt cd p

def Good (pv : PlanView) (cd : Bytes) : Prop := All cd (offsets pv)

theorem all_cons (cd : Bytes) (p : Nat) (ps : List Nat) :
    All cd (p :: ps) ↔ ValidAt cd p ∧ All cd ps := List.forall_mem_cons

theorem all_append (cd : Bytes) (a b : List Nat) :
    All cd (a ++ b) ↔ All cd a ∧ All cd b := List.forall_mem_append

theorem slots_g1 (n p : Nat) (rest : List WireSlot) :
    slotOffsets (List.replicate n .g1 ++ rest) p =
      consecutive n p ++ slotOffsets rest (p + n * 128) := by
  induction n generalizing p with
  | zero => simp [consecutive]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, slotOffsets, ih, consecutive,
      List.cons_append, show p + 128 + n*128 = p + (n+1)*128 by omega]

theorem slots_fr (n p : Nat) (rest : List WireSlot) :
    slotOffsets (List.replicate n .fr ++ rest) p = slotOffsets rest (p + n * 32) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, slotOffsets, ih,
      show p + 32 + n*32 = p + (n+1)*32 by omega]

theorem offsets_eq (pv : PlanView) :
    offsets pv = consecutive (plan pv).prefixG1Count (start pv) ++ [fPos pv, piPos pv] := by
  simp only [offsets, RepackedProofLayoutPlan.slots, List.append_assoc]
  rw [slots_g1, slots_fr, List.singleton_append, slotOffsets, slots_fr]
  rfl

theorem good_iff (pv : PlanView) (cd : Bytes) :
    Good pv cd ↔ All cd (consecutive (plan pv).prefixG1Count (start pv)) ∧
      ValidAt cd (fPos pv) ∧ ValidAt cd (piPos pv) := by
  rw [Good, offsets_eq, all_append, all_cons, all_cons]
  simp [All]

variable {pv : PlanView} {cd : Bytes}

theorem Good.enough (h : Good pv cd) : limit pv ≤ cd.size := by
  obtain ⟨b,hb,_⟩ := ((good_iff pv cd).mp h).2.2
  exact bytesTake_bound hb

theorem limit_eq (pv : PlanView) :
    limit pv = start pv + (plan pv).repackedLen := by
  unfold limit piPos fPos stop RepackedProofLayoutPlan.repackedLen
  simp only [show Generator.g1Bytes = 128 from rfl, show Generator.wordBytes = 32 from rfl]
  omega

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {codec : G1Codec G₁} {c₂ : G2Enc G₂} {product : PairingProduct}

theorem Good.decode (h : Good pv cd) (holds : Eip2537.Holds (P := P) codec c₂ product)
    {p : Nat} (hp : p ∈ offsets pv) :
    ∃ b Q, bytesTake cd p 128 = some b ∧ codec.ofEip? b = some Q ∧ codec.toEip Q = b := by
  obtain ⟨b,hb,hv⟩ := h p hp
  obtain ⟨Q,hq,he⟩ := (valid_iff_decode holds (bytesTake_size hb)).mp hv
  exact ⟨b,Q,hb,hq,he⟩

theorem decoded_slots (holds : Eip2537.Holds (P := P) codec c₂ product)
    (hc : codec.eipRoundtrip) {slots : List WireSlot} {p q : Nat}
    {ms : List (Msg FrR G₁)}
    (h : decodeSlots (p := r) codec cd slots p = some (ms,q)) :
    All cd (slotOffsets slots p) := by
  induction slots generalizing p ms q with
  | nil => simp [slotOffsets,All]
  | cons sl rest ih =>
    cases sl with
    | g1 =>
      rw [decodeSlots] at h
      obtain ⟨_,_,h₁⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,hb,h₂⟩ := Option.bind_eq_some_iff.mp h₁
      obtain ⟨Q,hq,h₃⟩ := Option.bind_eq_some_iff.mp h₂
      obtain ⟨⟨ms',q'⟩,hs,_⟩ := Option.bind_eq_some_iff.mp h₃
      rw [slotOffsets, all_cons]
      refine ⟨⟨b,hb,?_⟩, ih hs⟩
      rw [← hc b Q hq]
      exact holds.g1Valid Q
    | fr =>
      rw [decodeSlots] at h
      obtain ⟨_,_,h₁⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨ms',q'⟩,hs,_⟩ := Option.bind_eq_some_iff.mp h₁
      exact ih hs

theorem decoded (holds : Eip2537.Holds (P := P) codec c₂ product)
    (hc : codec.eipRoundtrip) {ms : List (Msg FrR G₁)} {inst : Array Word256}
    (h : decodeCalldata (p := r) pv.proofLayout pv.numInstances codec cd = some (ms,inst)) :
    Good pv cd := by
  have facts := decodeCalldata_facts _ _ _ _ _ _ h
  exact decoded_slots holds hc facts.2.2.2.2.2.2.2.2.1

#assert_axioms offsets_eq [propext, Quot.sound] native []
#assert_axioms Good.decode [propext, Classical.choice, Quot.sound] native []
#assert_axioms decoded [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
