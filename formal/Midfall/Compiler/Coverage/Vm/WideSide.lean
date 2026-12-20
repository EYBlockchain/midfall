import Midfall.Compiler.Coverage.Vm.WideOpening

/-! The native verdict discharges the panic exclusion. A checked transcript challenge discharges completeness. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] wideG1 wideG2
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

variable {R : Render r G₁z G2fold G₁z}
  {inst : Array (Fr r)} {π : Bytes}

/-- The opening challenge actually extracted by the native reader,
together with the two conditions of the frozen completeness statement. -/
def Regular (E : Tune) (vk : Key) (inst : Array (Fr r)) (π : Bytes) : Prop :=
  ∃ x, readPoint E vk inst (Transcript.initFromBytes π) = .ok x ∧
    x ^ vk.domain.n ≠ 1 ∧ x ≠ 0

theorem accepted (h : Replay fuel gi t job good bad) :
    LeanAcceptsAcc (job.render gi) keccak256 good.raw := by
  obtain ⟨v,hb⟩ := Decider.built h.generated
  exact (Decider.encoded (out := job.out) hb.engine.wire h.backend.codec.toG1CodecLaws
    h.verdicts.positiveArity h.positive.encoded).mp h.verdicts.accepted

theorem sound (h : LeanAcceptsAcc R keccak256 cd) :
    LoweringV2.SoundSide R keccak256 cd := by
  obtain ⟨ms,iw,inst,hd,hi,d,hp,_⟩ := h
  intro ms' iw' inst' hd' hi'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))
  cases Option.some.inj (hi'.symm.trans hi)
  rw [hp]
  exact nofun

theorem complete (hf : WireFacts R) (hc : G1CodecLaws R.E.g1)
    (hn : inst.size = R.cfg.numInstances) (he : LoweringV3.calldataOfV3 R π inst = .ok cd)
    (hr : Regular R.E R.vk inst π) : LoweringV2.CompleteSide R keccak256 cd := by
  obtain ⟨ms,hw,hd,hi⟩ := decode_of_encoding R hf hc hn he
  have wire := LoweringV3.decodeWire_wire R.E hc.compressedRoundtrip _ π hw
  obtain ⟨x,hx,hnr,hz⟩ := hr
  intro ms' iw' inst' S hd' hi' hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hd'.symm.trans hd))
  cases Option.some.inj (hi'.symm.trans hi)
  rw [wire] at hx
  have eq := Except.ok.inj ((opening hs).symm.trans hx)
  constructor <;> rw [eq]
  · exact hnr
  · exact hz

theorem inhabited (h : Replay fuel gi t job good bad)
    (hr : Regular gi.E gi.vk good.inputs good.proof) (Q : EvalObject) :
    HypothesesInhabitedW (job.render gi) Q Backend.product := by
  obtain ⟨v,hb⟩ := Decider.built h.generated
  have hacc := accepted h
  exact ⟨_,_,_,_,_,_,_,world h h.positive.method Q,hacc,sound hacc,
    complete (R := job.render gi) hb.engine.wire h.backend.codec.toG1CodecLaws
      h.verdicts.positiveArity h.positive.encoded hr⟩

#assert_axioms accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms inhabited [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
