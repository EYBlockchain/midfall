import Midfall.Compiler.Backend.Poseidon.Setup
import Midfall.Compiler.WidenedWitness.PoseidonPublic
import Midfall.Compiler.Coverage.Setup

/-! F1 with the same setup expressed by public G2 coordinates. The pin
only changes placement. Neither the mathematical verifier nor its calls
depend on that choice. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.F1.External

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance pinnedG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance pinnedG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open WidenedWitness

def widened : DeciderRequest.Input :=
  ⟨request.key,request.instances,none,request.tag,some (request.basis,publicPoint)⟩

def widenedBytes := DeciderRequest.encode widened

def externalInput : Backend.Input := { input with flags := widened.flags pinned }

theorem legal : Coverage.Legal pinned := by decide +kernel

theorem advertised : Coverage.Advertised pinned widened :=
  ⟨circuit,⟨request.sG2,publicPoint_bytes,setup⟩,trivial,legal⟩

theorem read : DeciderRequest.decode widenedBytes = some widened :=
  DeciderRequest.decode_encode _

theorem denotes : DeciderRequest.Denotes widenedBytes pinned externalInput :=
  ⟨widened,rfl,request.sG2,publicPoint_bytes,rfl⟩

theorem publicFrame :
    ∃ frame, DeciderRequest.frameOf widenedBytes = some (some frame) ∧
      frame.size = 768 ∧ Backend.product frame = true := by
  let x := widened.publicInput pinned request.basis publicPoint
  have h : widened.frame = some x.attestation :=
    DeciderRequest.Input.frame_public (xs := request.basis) (p := publicPoint) rfl pinned
  refine ⟨x.attestation,?_,DeciderRequest.Input.frame_size h,?_⟩
  · rw [DeciderRequest.frameOf,read,Option.map_some,h]
  · have hp := advertised.positive
    rw [h] at hp
    exact hp

theorem pinned_encodings {out : CertOut}
    (h : NativeSchedule.check externalInput.vk out.out.plan.proofLayout = true) :
    Decider.Enc externalInput out proof u = .ok calldata ∧
      Decider.Enc externalInput out invalid u = .ok changed :=
  encodings h

theorem same_native (π : Bytes) (ws : Array (Fr r)) :
    Decider.verify externalInput π ws = request.verify π ws :=
  Decider.plain rfl

def positive : Sample := ⟨proof,u,calldata⟩

def negative : Sample := ⟨invalid,u,changed⟩

theorem opposite (good : request.verify proof u = .ok ())
    (bad : ¬ request.verify invalid u = .ok ()) :
    Opposite externalInput positive negative := by
  refine ⟨rfl,rfl,call_sizes.2.2,?_,?_⟩
  · exact (same_native proof u).trans good
  · exact fun yes => bad ((same_native invalid u).symm.trans yes)

theorem pinnedCounts : Counts externalInput 19 48 3 :=
  ⟨counts.commitments,counts.evals,counts.points⟩

theorem replay {budget : Nat} {job : Decider.Build}
    (hg : Decider.generate budget externalInput pinned = some job)
    (calls : Opposite externalInput positive negative) :
    Replay budget externalInput pinned job positive negative :=
  replay_of_packets hg rfl keep_pinned calls pinnedCounts packet changed_packet

#assert_axioms legal [propext] native []
#assert_axioms advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms read [propext, Classical.choice, Quot.sound] native []
#assert_axioms denotes [propext, Classical.choice, Quot.sound] native []
#assert_axioms publicFrame [propext, Classical.choice, Quot.sound] native []
#assert_axioms pinned_encodings [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_native [propext, Classical.choice, Quot.sound] native []
#assert_axioms opposite [propext, Classical.choice, Quot.sound] native []
#assert_axioms pinnedCounts [propext, Classical.choice, Quot.sound] native []
#assert_axioms replay [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.F1.External
