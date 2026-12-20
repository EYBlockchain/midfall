import Midfall.Compiler.Compact.Decider
import Midfall.Compiler.Compact.PublicPlan

/-! Checked decider generation from a full public basis, encoded G2 point and a two-pair attestation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Decider (Target Build)

local instance publicBuildG₁ : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance publicBuildG₂ : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Public

set_option maxHeartbeats 1400000

variable {q : Public} {a : Sums G₁z} {s : G2fold}
  {fuel : Nat} {t : Target} {job : Build} {frameBytes : Bytes}

/-- Every step after planning uses the assembled bundle, VK, public
configuration and codec. No secret point representation is read. -/
theorem compile_eq (q : Public) (s : G2fold) (fuel : Nat) (t : Target)
    (b : Solidity.Bundle) :
    Decider.compile fuel q.context t b = Decider.compile fuel (q.model s) t b := rfl

def attempt (q : Public) (a : Sums G₁z) (fuel : Nat) (t : Target) (rel : Bool) :
    Option Build := do
  if Decider.admitInput q.context t then
    let b ← q.plan a t.mode rel
    Decider.compile fuel q.context t b
  else none

theorem attempt_eq {a : Sums G₁z} (h : q.Matches a) (hτ : q.Attested)
    (hs : q.Represents s) (fuel : Nat) (t : Target) (rel : Bool) :
    q.attempt a fuel t rel = Decider.attempt fuel (q.model s) t rel := by
  rw [attempt,admit_eq q s,plan_eq h hτ hs _ rel]
  rfl

def probe (q : Public) : Public :=
  {q with flags := Decider.probeFlags q.flags}

/-- The candidate files are pending a positive pairing response on the
returned bytes. A successful generation alone is not an attestation. -/
def pendingGenerate (q : Public) (fuel : Nat) (t : Target) : Option (Bytes × Build) :=
  if Decider.admitInput q.context t then
    let a := q.sums
    (Decider.choose t (q.attempt a fuel t) (fun _ =>
      (q.probe.attempt a (Decider.probeFuel q.cfg.numInstances)
        (.external (1,1)) false).filter Decider.reusable)).map
        fun b => (q.frame a,b)
  else none

theorem pending_generate_eq (hτ : q.Attested) (hs : q.Represents s)
    (fuel : Nat) (t : Target) :
    q.pendingGenerate fuel t =
      (Decider.generate fuel (q.model s) t).map fun job => (q.attestation,job) := by
  unfold pendingGenerate Decider.generate
  rw [admit_eq q s]
  split
  · dsimp only
    rw [funext (attempt_eq q.sums_ok hτ hs fuel t),
      attempt_eq (q := q.probe) (s := s) q.sums_ok hτ hs]
    rfl
  · rfl

theorem pending_generate_frame (hp : q.pendingGenerate fuel t = some (frameBytes,job)) :
    frameBytes = q.attestation ∧ frameBytes.size = 768 := by
  unfold pendingGenerate at hp
  split at hp
  · obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp hp
    have hf : frameBytes = q.attestation := (congrArg Prod.fst he).symm
    exact ⟨hf,hf.symm ▸ q.frame_size⟩
  · cases hp

private theorem right {A B : Type} {x : Option B} {a f : A} {j : B}
    (h : x.map (fun b => (a,b)) = some (f,j)) : x = some j := by
  obtain ⟨_,hx,he⟩ := Option.map_eq_some_iff.mp h
  exact hx.trans (congrArg some (congrArg Prod.snd he))

theorem pending_generate_ok (hp : q.pendingGenerate fuel t = some (frameBytes,job))
    (hf : Backend.product frameBytes = true) :
    ∃! s, q.Represents s ∧ Decider.generate fuel (q.model s) t = some job ∧
      Release.Coherent (q.model s) ∧ ∃ v, Decider.Built fuel (q.model s) t job v := by
  have ht := q.attested_iff.mp ((pending_generate_frame hp).1 ▸ hf)
  obtain ⟨s,⟨hs,_⟩,_⟩ := represent ht
  have hj := right ((pending_generate_eq ht hs fuel t).symm.trans hp)
  exact ⟨s,⟨hs,hj,Compact.generate_ok hj⟩,fun _ h => Ceremony.Input.unique h.1 hs⟩

/-- Query the public frame and withhold the candidate if the oracle
does not attest it. Soundness needs only the positive answer on this
one frame to agree with the public pairing predicate. -/
def reviewedGenerate (q : Public) (fuel : Nat) (t : Target) (oracle : Bytes → Bool) :
    Option Build := do
  let (f,job) ← q.pendingGenerate fuel t
  if oracle f then some job else none

theorem reviewed_generate_ok {oracle : Bytes → Bool}
    (hp : q.reviewedGenerate fuel t oracle = some job)
    (h : oracle q.attestation = true → Backend.product q.attestation = true) :
    ∃! s, q.Represents s ∧ Decider.generate fuel (q.model s) t = some job ∧
      Release.Coherent (q.model s) ∧ ∃ v, Decider.Built fuel (q.model s) t job v := by
  obtain ⟨⟨f,j⟩,hbody,hj⟩ := Option.bind_eq_some_iff.mp hp
  dsimp only at hj
  split at hj
  · rename_i ho
    cases hj
    rw [(pending_generate_frame hbody).1] at ho hbody
    exact pending_generate_ok hbody (h ho)
  contradiction

end Public

#assert_axioms Public.attempt_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.compile_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.pending_generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.pending_generate_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.pending_generate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.reviewed_generate_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact
