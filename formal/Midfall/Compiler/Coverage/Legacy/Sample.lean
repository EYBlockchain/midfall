import Midfall.Compiler.Coverage.Legacy.Pin
import Midfall.Compiler.Coverage.External.Source

/-! Retain the exact arithmetic test from a successful probe, independently of the enclosing verifier file. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Legacy

open Midfall.Generator.PlanNew
open Midfall.Generator.QuotientFold
open Solidity (Artifact Bundle)
open Payload (Realized Sites Ground)
open Pcs (needed)
variable {b k : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {B : Bundle} {l : Vm.Plan} {w : Halo2VerifyingKey} {o : CertOut}
  {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient}
  {m : Model} {z : Flow.Site} {s₀ : Streams}
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192


open Decider (Build Variant)
open Evaluator (renderWith)
variable {job : Build} {fuel : Nat} {v : Variant}

theorem original (h : Decider.plan (P := pairingC) gi .qvm false = some B) :
    Generates (P := pairingC) gi B.base.output := by
  obtain ⟨ar,ha,hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨B',hb',hh⟩ := Option.bind_eq_some_iff.mp hb
  split at hh
  · cases hh
    rw [(Decider.assembled hb').1]
    obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp ha
    exact Opening.option_ok ho
  · contradiction

structure Sample (gi : DeciderRequest.Model) (B : Bundle) (ext : QuotientExternal)
    (a : PlannedQuotient) : Prop where
  output : Generates (P := pairingC) gi B.base.output
  fits : Decider.Reusable B.base.output.out.plan
  pieces : Decider.Assembled gi B
  external : B.base.output.out.model.quotientExternal = some ext
  selected : B.base.output.out.plan.quotient = some a
  checked : Evaluator.check 1024 gi.vk B.base.output B.reads B.pieces ext
    (renderWith B.base.output ext a) = true

theorem record (hp : Decider.plan (P := pairingC) gi .qvm false = some B)
    (hs : Decider.select B (.external pin) = some v)
    (hv : Decider.evaluate fuel gi B v = true)
    (hr : Decider.Reusable B.base.output.out.plan) :
    ∃ ext a, Sample gi B ext a := by
  cases Decider.selected hs with
  | @external ext _ src hx hu he =>
    unfold Evaluator.render at he
    rw [hx] at he
    cases hq : B.base.output.out.plan.quotient with
    | none => rw [hq] at he; contradiction
    | some a =>
      have hv' : Decider.evaluate fuel gi B
          (.pinned ext pin (renderWith B.base.output ext a)) = true := by
        rw [← Option.some.inj (hs.symm.trans (External.choose hx hq pin))]
        exact hv
      simp only [Decider.evaluate,Bool.and_eq_true] at hv'
      exact ⟨ext,a,original hp,hr,(Decider.planned hp).toAssembled,hx,hq,hv'.2.1.1⟩

theorem sample (h : Decider.attempt (P := pairingC) fuel gi (.external pin) false = some job)
    (hr : Decider.Reusable job.out.out.plan) :
    ∃ ext a, Sample gi job.bundle ext a := by
  unfold Decider.attempt at h
  split at h
  · obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h
    · rename_i ok
      cases h
      simp only [Decider.validate,Bool.and_eq_true] at ok
      exact record hb hv ok.1.1.1 hr
    · contradiction
  · contradiction

end Legacy


#assert_axioms Legacy.original [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.record [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.sample [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
