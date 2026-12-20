import Midfall.Compiler.Coverage.SyntaxTwoLeafLiteral
import Midfall.Compiler.Backend.Poseidon.Scalar

/-! Check bounded portions of both wire formats and consume the reassembled messages exactly once. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open WidenedWitness
open Midfall.LoweringV3

namespace Segment

def packed : Message → List UInt8
  | .fr s => (frToRepr s).data.toList
  | .g1 p => (Backend.F1.Fast.repr.val (g1zPair p)).data.toList

def expanded : Message → List UInt8
  | .fr s => (Backend.F1.Fast.encode s.val 32).data.toList
  | .g1 p => (Backend.F1.Fast.eip p).data.toList

theorem packed_eq (ms : List Message) : wire ms = ms.flatMap packed := by
  apply congrArg (List.flatMap · ms)
  funext m
  cases m with
  | fr => rfl
  | g1 p =>
    change (g1CodecC.toCompressed p).data.toList = _
    rw [compressed_eq, Backend.F1.Fast.repr.property]
    rfl

theorem expanded_eq (ms : List Message) : payload ms = ms.flatMap expanded := by
  apply congrArg (List.flatMap · ms)
  funext m
  cases m with
  | fr s =>
    change (natToBytesBE s.val 32).data.toList = _
    rw [Backend.F1.Fast.encode_eq]
    rfl
  | g1 p =>
    change (g1CodecC.toEip p).data.toList = _
    rw [Backend.F1.Fast.eip_eq]
    rfl

def Exact (ms : List Message) (x y : List UInt8) : Prop :=
  x = ms.flatMap packed ∧ y = ms.flatMap expanded

theorem Exact.join {ms ns : List Message} {u v x y : List UInt8}
    (h : Exact ms u v) (g : Exact ns x y) : Exact (ms ++ ns) (u ++ x) (v ++ y) := by
  simp only [Exact,List.flatMap_append,← h.1,← h.2,← g.1,← g.2,and_self]

theorem Exact.packet {ms : List Message} {x y : List UInt8}
    {π p cd : Bytes} {u : Array (Fr r)} (h : Exact ms x y)
    (hs : ms.map Msg.slot = slots 32 102 5)
    (hx : π.data.toList = x) (hy : p.data.toList = y)
    (hp : p.size = 7776)
    (hc : cd.data.toList = header 7776 ++ p.data.toList ++ WidenedWitness.instances u) :
    Wire π u cd ms 32 102 5 := by
  refine ⟨hs, ?_, ?_⟩
  · rw [packed_eq]
    exact hx.trans h.1
  · have hb : payload ms = p.data.toList := (expanded_eq ms).trans (hy.trans h.2).symm
    rw [call,hb,show p.data.toList.length = 7776 from hp]
    exact hc

end Segment

#assert_axioms Segment.packed_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Segment.expanded_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Segment.Exact.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Segment.Exact.packet [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
