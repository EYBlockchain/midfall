import Midfall.Compiler.Coverage.Vm.WidePins
import Midfall.Compiler.Coverage.Vm.WideRegular

/-! All widened hypotheses at one accepted call in the same deployed world as the generated files. -/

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

open WidenedWitness (testPin)

/-- Validity for the active checked compiler. Its program and parser are
those of Decider, and an external evaluator must be the emitted file. -/
structure SourceValidity (fuel : Nat) (gi : Backend.Input) (t : Target)
    (job : Build) (Q : EvalObject) : Prop where
  generated : Decider.generate fuel gi t = some job
  inspected : ∃ v, Decider.Built fuel gi t job v
  correct : Decider.Correct gi t job
  supported : SupportedW (job.render gi)
  env : EnvAgrees gi.E gi.vk (job.render gi).pv
    (job.render gi).params (job.render gi).sG2gen
  payload : LoweringV3.PayloadAgrees (job.render gi)
  callee : Object gi t job Q
  pin : isExternal (job.render gi) →
    (job.render gi).flags.expectedQuotient = some testPin ∧
    (job.render gi).consts.lookup "EXPECTED_QUOTIENT_LENGTH" = some testPin.1 ∧
    (job.render gi).consts.lookup "EXPECTED_QUOTIENT_CODEHASH_WORD" = some testPin.2.toNat ∧
    0 < testPin.1 ∧ testPin.1 < 2 ^ 256
  fallback : isExternal (job.render gi) → ∃ src ext q, job.files.evaluator = some src ∧
    (job.render gi).model.quotientExternal = some ext ∧
    Q.outMptr = (job.render gi).pv.memory.quotientReturnMptr ∧
    Q.body = Evaluator.generated job.out ext q ∧
    Evaluator.Bound src Q.body ∧ Evaluator.PublicAPI job.out ext q src

/-- Keep the original witnesses explicit. In particular the existential
inside HypothesesInhabitedW uses the same account, calldata, render and
fresh state that execute in both observations. -/
structure Joint (fuel : Nat) (gi : Backend.Input) (t : Target) (job : Build)
    (good bad : Sample) (Q : EvalObject) : Prop extends Replay fuel gi t job good bad where
  validated : SourceValidity fuel gi t job Q
  concrete : let C := context t job
    let L := shell C.world
    WorldW (job.render gi) Q Backend.product C.world L keccak256 C.authorized (addr C) good.raw
      (Solidity.fresh C.world good.raw) (evalModel Q C.world L (addr C))
  acceptance : LeanAcceptsAcc (job.render gi) keccak256 good.raw
  soundSide : LoweringV2.SoundSide (job.render gi) keccak256 good.raw
  completeSide : LoweringV2.CompleteSide (job.render gi) keccak256 good.raw
  hypotheses : HypothesesInhabitedW (job.render gi) Q Backend.product

theorem joint (h : Replay fuel gi t job good bad)
    (hr : Regular gi.E gi.vk good.inputs good.proof) :
    ∃ Q, Joint fuel gi t job good bad Q := by
  obtain ⟨v,hb⟩ := Decider.built h.generated
  obtain ⟨Q,hq⟩ := bound_object h
  have ha := accepted h
  have hs := sound ha
  have hc := complete (R := job.render gi) hb.engine.wire h.backend.codec.toG1CodecLaws
    h.verdicts.positiveArity h.positive.encoded hr
  have hw := world h h.positive.method Q
  exact ⟨Q,h,⟨h.generated,⟨v,hb⟩,h.source,h.source.supported,hb.engine.env,hb.engine.key,
    hq,pins h,bound hq⟩,hw,ha,hs,hc,⟨_,_,_,_,_,_,_,hw,ha,hs,hc⟩⟩

#assert_axioms joint [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
