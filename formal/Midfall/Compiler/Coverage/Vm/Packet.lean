import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Bounds

/-! The checker scans actual byte boundaries. The compiler places a non-expression fold instruction after every interpreted body, so even a suffix containing arbitrary opcodes cannot change the split. Native markers own their whole encoding. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}

variable {pool : List Word256} {pre post : List Nat} {sf : SelectorFoldPlan}
  {items : List QuotientProgramItem} {p : QuotientProgramItem} {i : QuotientIdentity}
  {ps : List Vm.Packet} {pk : Vm.Packet}


def split (base : Nat) (p : QuotientProgramItem) : Vm.Packet :=
  ⟨p,match p with
    | .identity i => bytes (Arithmetic.emit base i.expr)
    | _ => []⟩

theorem packet_bytes (q : QuotientProgramPlan) (n : Nat) (p : QuotientProgramItem) :
    (split n p).bytes q = bytes (packet q.selectorFold n p) := by
  cases p with
  | identity i =>
    rw [packet,bytes_append,split,Vm.Packet.bytes,Arithmetic.fold]
    cases hi : i.target <;> simp [hi,bytes,Arithmetic.Op.bytes,Arithmetic.Op.payload,
      Arithmetic.Op.code,Vm.two,Arithmetic.two]
  | nativeIdentity | nativePermutation | nativeLookup => rfl

theorem stop_fold (sf : SelectorFoldPlan) (i : QuotientIdentity)
    (pool : List Word256) (post : List Nat) :
    Stops pool ((Arithmetic.fold sf i).bytes ++ post) := by
  intro pre
  rw [Arithmetic.fold]
  cases i.target with
  | main => exact stop_main ..
  | selector k => exact stop_selector ..

theorem width_fold (ht : Vm.targetOk q i (Selector.name q.sortedSimple (Selector.slot i)) = true) :
    Octets (Arithmetic.fold q.selectorFold i).bytes := by
  rw [Arithmetic.fold]
  cases hi : i.target with
  | main => exact List.forall_mem_singleton.mpr (show qOpFoldMain < 256 by decide)
  | selector c =>
    simp only [Vm.targetOk,hi,decide_eq_true_eq] at ht
    exact ((two_width ht.2.2.2.2).cons ht.1).cons (show qOpFoldSelector < 256 by decide)

def scanned (p : QuotientProgramItem) (pool : List Word256) (bs : List Nat) : List Nat :=
  match p with
  | .identity _ => bs.take (Vm.scan bs pool bs.length 0)
  | _ => []

structure Safe (f : Vm.Frame) (rows : Gates) (z : PlannedQuotient)
    (n : Nat) (p : QuotientProgramItem) : Prop where
  check : (split n p).check f rows z = true
  width : Octets ((split n p).bytes z.plan)
  body : ∀ post, scanned p z.build.consts ((split n p).bytes z.plan ++ post) = (split n p).body

theorem Safe.packetize (h : Safe f rows z n p)
    (items : List QuotientProgramItem) (post : List Nat) :
    Vm.packetize z.plan z.build.consts (p :: items)
        ((split n p).bytes z.plan ++ post) =
      split n p :: Vm.packetize z.plan z.build.consts items post := by
  have hb := h.body post
  change (⟨p,scanned p z.build.consts ((split n p).bytes z.plan ++ post)⟩ : Vm.Packet) ::
    Vm.packetize z.plan z.build.consts items (((split n p).bytes z.plan ++ post).drop
      ((⟨p,scanned p z.build.consts ((split n p).bytes z.plan ++ post)⟩ : Vm.Packet).bytes z.plan).length) = _
  rw [hb]
  change (split n p) :: Vm.packetize _ _ _
    (((split n p).bytes z.plan ++ post).drop ((split n p).bytes z.plan).length) = _
  rw [List.drop_left]

theorem width_packet (hb : Octets (bytes (Arithmetic.emit n i.expr)))
    (ht : Vm.targetOk q i (Selector.name q.sortedSimple (Selector.slot i)) = true) :
    Octets ((split n (.identity i)).bytes q) := by
  rw [packet_bytes,packet,bytes_append]
  apply hb.append
  simpa [bytes] using width_fold ht

theorem scan_packet {e : Direct.Expr FrR}
    (hp : Placed pool n (values (tree f e))) (hb : pool.length ≤ 65536)
    (hs : Vm.resolved f e = true) (he : i.expr = tree f e)
    (q : QuotientProgramPlan) (post : List Nat) :
    let bs := (split n (.identity i)).bytes q ++ post
    bs.take (Vm.scan bs pool bs.length 0) = (split n (.identity i)).body := by
  obtain ⟨ds,hd,_⟩ := produced hp hb (supports hs)
  dsimp only
  rw [packet_bytes,packet,bytes_append,show bytes [Arithmetic.fold q.selectorFold i] =
    (Arithmetic.fold q.selectorFold i).bytes by simp [bytes],he,List.append_assoc]
  let os := Arithmetic.emit n (tree f e)
  let suffix := (Arithmetic.fold q.selectorFold i).bytes ++ post
  have hf : os.length ≤ (bytes os ++ suffix).length := by
    rw [List.length_append]
    exact (capacity os).trans (Nat.le_add_right ..)
  have hx := hd.scan [] (stop_fold q.selectorFold i pool post) hf
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hx
  rw [hx,List.take_left,split]
  simp only [he]

theorem safe_identity (hr : Stream v f rows) (h : Linked f rows parts)
    (hs : Ready v f) (hq : z.plan = choice f.meta_ parts)
    (hb : z.build.consts.length ≤ 65536) (hi : i ∈ parts.gates)
    (hp : Placed z.build.consts n (constants (.identity i))) :
    Safe f rows z n (.identity i) := by
  obtain ⟨b,e,he,ht,hw⟩ := h.callback hi
  have hgate : i ∈ parts.allIdentities := List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ hi))
  have hok : Vm.targetOk z.plan i (Selector.name z.plan.sortedSimple (Selector.slot i)) = true := by
    rw [hq,← package_eq]
    exact h.sizes.target f.meta_ 0 [] hgate
  have ho : Vm.targetOk z.plan i b = true := by
    rw [hq] at hok ⊢
    rw [← ht]
    exact hok
  have hres := hr.resolved hs (b,e) (List.mem_iff_getElem?.mpr ⟨_,he⟩)
  rw [constants,hw] at hp
  refine { check := ?_, width := ?_, body := ?_ }
  · simp only [split,Vm.Packet.check,he,ho,hw,Bool.true_and]
    exact accepted hp hb hres
  · refine width_packet ?_ hok
    obtain ⟨ds,hd,_⟩ := produced hp hb (supports hres)
    rw [hw]
    exact hd.width
  · intro post
    exact scan_packet hp hb hres hw _ _

end Emit

end Qvm

#assert_axioms Qvm.Emit.packet_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.stop_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.width_fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Safe.packetize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.width_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.scan_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.safe_identity [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

