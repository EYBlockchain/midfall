import Midfall.Compiler.WidenedWitness.Wire
import Midfall.Compiler.Decider.Certificate
import Midfall.Compiler.WidenedWitness.Hash

/-! Deployment and two observations in one initialized source environment.
For external QVM the one-byte image supplies the size and digest only.
The execution relation selects the evaluator from the same emitted files.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.WidenedWitness

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance siteG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance siteG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Decider

def keyAddress : U256 := 0x100

def evaluatorAddress : U256 := 0x101

/-- The public CLI's test-only account image. -/
def image : Bytes := ⟨#[0]⟩

def site : Site := some (evaluatorAddress, image)

def testPin : Evaluator.Pin :=
  (1,0xbc36789e7a1e281436464229828f817d6612f7b477d66591ff96a9e064bcc98a)

def pinned : Target := .external testPin

set_option maxRecDepth 32768 in
theorem image_pin : Site.pin site = some testPin := by
  change some (image.size,keccak256 image) = _
  rw [Backend.Digest.blockHash_eq]
  decide +kernel

theorem site_ready : Site.Ready site keyAddress := by
  intro q code hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hs)
  unfold Evaluator.Separate
  decide +kernel

def placement (t : Target) : Site := if t.pin.isSome then site else none

theorem placement_ready (t : Target) : Site.Ready (placement t) keyAddress := by
  unfold placement
  split
  · exact site_ready
  · exact Site.inline _

def chosen (t : Target) : Prop := t.pin = none ∨ t.pin = some testPin

theorem pin_eq {t : Target} (h : chosen t) : t.pin = Site.pin (placement t) := by
  unfold placement
  rcases h with h|h
  · rw [h]
    rfl
  · rw [h]
    exact image_pin.symm

theorem keep_pinned : chosen pinned := Or.inr rfl

def context (t : Target) (job : Build) : Decider.Context :=
  Site.context (placement t) job.out {} keyAddress

structure Sample where
  proof : Bytes
  inputs : Array (Fr r)
  raw : Bytes

structure Opposite (gi : Backend.Input) (good bad : Sample) : Prop where
  positiveArity : good.inputs.size = gi.cfg.numInstances
  negativeArity : bad.inputs.size = gi.cfg.numInstances
  distinct : good.raw ≠ bad.raw
  accepted : Decider.Native gi good.proof good.inputs
  rejected : ¬ Decider.Native gi bad.proof bad.inputs

structure Encoded (gi : Backend.Input) (job : Build) (s : Sample) : Prop where
  encoded : job.encode gi s.proof s.inputs = .ok s.raw
  method : Runtime.Method s.raw

/-- The unique positive observation returns precisely ABI true. The
unique negative observation halts. Neither call commits world changes. -/
structure Observed (job : Build) (C : Decider.Context) (good bad : Sample) : Prop where
  positive : ∃! o, Decider.Run Backend.product Backend.gas job.files C good.raw o
  returned : ∀ o, Decider.Run Backend.product Backend.gas job.files C good.raw o →
    Solidity.Yes (Solidity.fresh C.world good.raw) o
  negative : ∃! o, Decider.Run Backend.product Backend.gas job.files C bad.raw o
  halted : ∀ o, Decider.Run Backend.product Backend.gas job.files C bad.raw o →
    Solidity.No (Solidity.fresh C.world bad.raw) o

structure Replay (budget : Nat) (gi : Backend.Input) (t : Target)
    (job : Build) (good bad : Sample) : Prop where
  generated : Decider.generate budget gi t = some job
  rechecked : Decider.check budget gi t job.files = true
  source : Decider.Correct gi t job
  backend : Release.BackendLaws gi Backend.product Backend.gas
  pinned : t.pin = Site.pin (placement t)
  initialized : Initialized Backend.product Backend.gas job.files
    (Site.put (placement t) {}) keyAddress (Deploy.encode keyAddress (Site.account (placement t)))
    (context t job)
  installed : Installed job.out t.pin (context t job)
  execution : Decider.Execution gi job Backend.product Backend.gas (context t job)
  verdicts : Opposite gi good bad
  positive : Encoded gi job good
  negative : Encoded gi job bad
  observations : Observed job (context t job) good bad

variable {budget : Nat} {gi : Backend.Input} {t : Target} {job : Build}
  {good bad : Sample}

theorem backend (hi : Backend.install gi = gi) :
    Release.BackendLaws gi Backend.product Backend.gas := by
  rw [← hi]
  exact ⟨Backend.holds,Backend.codec,Backend.functional⟩

theorem replay_of_generated (hg : Decider.generate budget gi t = some job)
    (hi : Backend.install gi = gi) (hp : chosen t) (calls : Opposite gi good bad)
    (hgo : job.encode gi good.proof good.inputs = .ok good.raw)
    (hbad : job.encode gi bad.proof bad.inputs = .ok bad.raw) :
    Replay budget gi t job good bad := by
  obtain ⟨v,h⟩ := built hg
  have laws := backend hi
  have init := h.start (W := {}) laws rfl (by decide : keyAddress.toNat < 2^160)
    (placement_ready t) (pin_eq hp)
  have exe := h.after laws (can_sample _ _) init
  obtain ⟨ok,yes⟩ := exe.observe hgo
  obtain ⟨no,fail⟩ := exe.observe hbad
  exact ⟨hg,check_iff.mpr ⟨job,hg,rfl⟩,h.correct,laws,pin_eq hp,
    init,(h.initialized laws init).1,exe,calls,
    ⟨hgo,h.method_of_encoding laws.codec.toG1CodecLaws hgo⟩,
    ⟨hbad,h.method_of_encoding laws.codec.toG1CodecLaws hbad⟩,
    ⟨ok,fun o ho => (yes o ho).1.mpr calls.accepted,
      no,fun o ho => (fail o ho).2.mpr calls.rejected⟩⟩

theorem replay_of_packets {a b c : Nat} {ms ns : List Message}
    (hg : Decider.generate budget gi t = some job)
    (hi : Backend.install gi = gi) (hp : chosen t) (calls : Opposite gi good bad)
    (hs : Counts gi a b c)
    (hgo : Wire good.proof good.inputs good.raw ms a b c)
    (hbad : Wire bad.proof bad.inputs bad.raw ns a b c) :
    Replay budget gi t job good bad := by
  obtain ⟨v,h⟩ := built hg
  have hc : gi.E.g1 = g1CodecC := by rw [← hi]; rfl
  exact replay_of_generated hg hi hp calls
    (hgo.encoded hc calls.positiveArity hs h.engine.schedule)
    (hbad.encoded hc calls.negativeArity hs h.engine.schedule)

#assert_axioms image_pin [propext, Classical.choice, Quot.sound] native []
#assert_axioms site_ready [propext, Quot.sound] native []
#assert_axioms placement_ready [propext, Quot.sound] native []
#assert_axioms pin_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms keep_pinned [propext] native []
#assert_axioms backend [propext, Classical.choice, Quot.sound] native []
#assert_axioms replay_of_generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms replay_of_packets [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.WidenedWitness
