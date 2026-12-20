import Midfall.Compiler.Payload

/-!
Reconstruct the byte stream from the *actual* planner entries. An
untrusted scan proposes a body for each interpreted entry. Re-encoding
every fold and callback and comparing the concatenation to the full build
binds those bodies to their order, selectors and marker operands.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

structure Packet where
  item : QuotientProgramItem
  body : List Nat

def two (x : Nat) : List Nat := [x / 256, x % 256]

def Packet.bytes (plan : QuotientProgramPlan) (p : Packet) : List Nat :=
  match p.item with
  | .identity i =>
    match i.target with
    | .main => p.body ++ [qOpFoldMain]
    | .selector s =>
       p.body ++ ([qOpFoldSelector, s] ++ two ((plan.selectorFold.gapFor i).getD 0))
  | .nativeIdentity n => qOpNativeIdentity :: two n
  | .nativePermutation => [qOpNativePermutation]
  | .nativeLookup => [qOpNativeLookup]

/-- Only a hint. Stopping at an invalid instruction cannot make it valid. -/
def scan (bs : List Nat) (cs : List Word256) : Nat → Nat → Nat
  | 0, pc => pc
  | n+1, pc =>
    match decodeOp bs cs pc with
    | some op => scan bs cs n (pc + op.width)
    | none => pc

def packetize (plan : QuotientProgramPlan) (cs : List Word256) :
    List QuotientProgramItem → List Nat → List Packet
  | [], _ => []
  | i :: is, bs =>
    let body := match i with
      | .identity _ => bs.take (scan bs cs bs.length 0)
      | _ => []
    let p := Packet.mk i body
    p :: packetize plan cs is (bs.drop (p.bytes plan).length)

theorem packetize_items (plan : QuotientProgramPlan) (cs : List Word256)
    (items : List QuotientProgramItem) (bs : List Nat) :
    (packetize plan cs items bs).map Packet.item = items := by
  induction items generalizing bs with
  | nil => rfl
  | cons i is ih => simp only [packetize, List.map_cons, ih]

def packets (q : PlannedQuotient) : List Packet :=
  packetize q.plan q.build.consts q.plan.items (bytesToNats q.build.bytes)

theorem packets_items (q : PlannedQuotient) : (packets q).map Packet.item = q.plan.items :=
  packetize_items _ _ _ _

abbrev Rows := List (Identity FrR)

/-- Resolve selector slots against sorted fixed column numbers. -/
def targetOk (plan : QuotientProgramPlan) (i : QuotientIdentity) (b : Option Nat) : Bool :=
  match i.target with
  | .main => decide (b = none)
  | .selector s => decide (s < 256 ∧ b.isSome ∧ plan.sortedSimple[s]? = b ∧
      (plan.selectorFold.gapFor i).isSome ∧ (plan.selectorFold.gapFor i).getD 0 < 65536)

def Packet.check (f : Frame) (rows : Rows) (q : PlannedQuotient) (p : Packet) : Bool :=
  match p.item with
  | .identity i =>
    match rows[i.meta_.globalIndex]? with
    | some (b, e) => targetOk q.plan i b && checkRow f e p.body q.build.consts
    | none => false
  | .nativeIdentity n => decide (n < 65536 ∧ n < q.plan.nativeIdentities.length)
  | .nativePermutation => q.plan.hasNativePermutation
  | .nativeLookup => q.plan.hasNativeLookup

def checkStream (f : Frame) (rows : Rows) (q : PlannedQuotient) : Bool :=
  decide ((packets q).flatMap (Packet.bytes q.plan) = bytesToNats q.build.bytes) &&
    (packets q).all (Packet.check f rows q)

theorem checkStream_iff (f : Frame) (rows : Rows) (q : PlannedQuotient) :
    checkStream f rows q = true ↔
      (packets q).flatMap (Packet.bytes q.plan) = bytesToNats q.build.bytes ∧
      ∀ p ∈ packets q, p.check f rows q = true := by
  simp [checkStream]

theorem checked_packet {f : Frame} {rows : Rows} {q : PlannedQuotient}
    (ok : checkStream f rows q = true)
    {p : Packet} (mem : p ∈ packets q) {i : QuotientIdentity} (hi : p.item = .identity i) :
    ∃ b e, rows[i.meta_.globalIndex]? = some (b, e) ∧ targetOk q.plan i b = true ∧
      checkRow f e p.body q.build.consts = true := by
  have h := ((checkStream_iff f rows q).mp ok).2 p mem
  simp only [Packet.check, hi] at h
  split at h
  · rename_i b e hr
    exact ⟨b, e, hr, Bool.and_eq_true_iff.mp h⟩
  · contradiction

#assert_axioms packets_items [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_packet [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
