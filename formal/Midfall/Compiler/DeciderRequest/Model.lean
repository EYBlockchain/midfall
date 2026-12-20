import Midfall.Compiler.DeciderRequest.Format
import Midfall.Compiler.Compact.DeciderPublic

/-! Map an input file and target to a unique native verifier without exposing a ceremony exponent. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.DeciderRequest

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
open Request (Codec Octets pack unpack)
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Decider (Build Target Files)
variable {q : Input} {bs : Bytes} {t : Target} {fuel maxK : Nat}
  {job : Build} {f : Option Bytes} {files : Files}

abbrev Model := GenInput r G₁z G2fold G₁z

/-- Positive evidence applies to exactly the frame returned by generation.
The built-in public test setup uses no oracle. -/
def Positive : Option Bytes → Prop
  | none => True
  | some frame => Backend.product frame = true

namespace Input

def cfg (q : Input) : GeneratorConfig :=
  { GeneratorConfig.new q.instances 1 with
    accumulator := q.accOffset.map fun i => Generator.AccumulatorEncoding.new i 7 56 }

def flags (q : Input) (t : Target) : RenderFlags :=
  {separate := true, trace := false, gasCheckpoints := false,
   externalQuotient := t.pin.isSome, expectedQuotient := t.pin, provenance := q.tag}

/-- Seed for `Compact.testGenerate`. The full setup is installed by
`testInput` or by the matching compact compiler specialization. -/
def seed (q : Input) (t : Target) : Model :=
  let x : Release.Pinned.Request := ⟨q.key,[],g2foldExp 1,q.instances,q.tag⟩
  {x.input with cfg := q.cfg,flags := q.flags t}

def publicInput (q : Input) (t : Target) (xs : List G₁z) (p : Ceremony.Point) :
    Compact.Public := ⟨q.key,xs,p,q.cfg,q.flags t⟩

/-- The non-executable model of a public input is determined by the
supplied G2 bytes. The test case has no supplied scalar or point. -/
def Denotes (q : Input) (t : Target) (gi : Model) : Prop :=
  match q.setup with
  | none => gi = Compact.testInput (q.seed t)
  | some (xs,p) => ∃ s, (q.publicInput t xs p).Represents s ∧
      gi = (q.publicInput t xs p).model s

/-- The public frame depends only on setup and the circuit domain,
independently of quotient placement, pin and optimization choices. -/
def frame (q : Input) : Option Bytes :=
  match q.setup with
  | none => none
  | some (xs,p) => some ((q.publicInput .qvm xs p).attestation)

variable {gi gj : Model} {xs : List G₁z} {p : Ceremony.Point}

theorem frame_public (hs : q.setup = some (xs,p)) (t : Target) :
    q.frame = some (q.publicInput t xs p).attestation := by
  rw [frame,hs]
  rfl

theorem frame_test (hs : q.setup = none) : q.frame = none := by rw [frame,hs]

theorem frame_iff : q.frame.isSome = q.setup.isSome := by
  unfold frame
  cases q.setup <;> rfl

theorem frame_size {frameBytes : Bytes} (h : q.frame = some frameBytes) :
    frameBytes.size = 768 := by
  cases hs : q.setup with
  | none => rw [frame_test hs] at h; cases h
  | some a =>
    rcases a with ⟨xs,p⟩
    rw [frame_public hs .qvm] at h
    exact (congrArg ByteArray.size (Option.some.inj h).symm).trans
      (Compact.Public.frame_size (q.publicInput .qvm xs p))

theorem Denotes.unique (h : q.Denotes t gi) (k : q.Denotes t gj) : gi = gj := by
  unfold Denotes at h k
  cases hs : q.setup with
  | none => rw [hs] at h k; exact h.trans k.symm
  | some a =>
    rcases a with ⟨xs,p⟩
    rw [hs] at h k
    obtain ⟨s,hs,rfl⟩ := h
    obtain ⟨u,hu,rfl⟩ := k
    rw [Ceremony.Input.unique hs hu]

theorem resolve (h : Positive q.frame) (t : Target) : ∃! gi, q.Denotes t gi := by
  have existsModel : ∃ gi, q.Denotes t gi := by
    cases hs : q.setup with
    | none =>
      exact ⟨Compact.testInput (q.seed t),by rw [Denotes,hs]⟩
    | some a =>
      rcases a with ⟨xs,p⟩
      rw [frame_public hs t,Positive] at h
      have ht := (q.publicInput t xs p).attested_iff.mp h
      obtain ⟨s,⟨hs',_⟩,_⟩ := Compact.Public.represent ht
      refine ⟨(q.publicInput t xs p).model s,?_⟩
      unfold Denotes
      rw [hs]
      exact ⟨s,hs',rfl⟩
  obtain ⟨gi,hi⟩ := existsModel
  exact ⟨gi,hi,fun _ hj => hj.unique hi⟩

theorem Denotes.fields (h : q.Denotes t gi) :
    gi.vk = q.key ∧ gi.cfg = q.cfg ∧ gi.flags = q.flags t := by
  unfold Denotes at h
  split at h
  · subst gi
    exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨_,_,rfl⟩ := h
    exact ⟨rfl,rfl,rfl⟩

theorem Denotes.laws (h : q.Denotes t gi) :
    Release.BackendLaws gi Backend.product Backend.gas := by
  unfold Denotes at h
  split at h
  · subst gi
    exact ⟨Backend.holds,Backend.codec,Backend.functional⟩
  · obtain ⟨_,_,rfl⟩ := h
    exact Compact.Public.laws _ _

end Input

/-- A byte string denotes a verifier input through its canonical
request and the public point relation alone. -/
def Denotes (bs : Bytes) (t : Target) (gi : Model) : Prop :=
  ∃ q, encode q = bs ∧ q.Denotes t gi

/-- Outer none means malformed input. Inner none selects the test vector. -/
def frameOf (bs : Bytes) : Option (Option Bytes) := (decode bs).map Input.frame

def Attested (bs : Bytes) : Prop := ∃ f, frameOf bs = some f ∧ Positive f

variable {gi gj : Model}

theorem Denotes.unique (h : Denotes bs t gi) (k : Denotes bs t gj) : gi = gj := by
  obtain ⟨x,hx,hi⟩ := h
  obtain ⟨y,hy,hj⟩ := k
  cases injective (hx.trans hy.symm)
  exact hi.unique hj

theorem Denotes.laws (h : Denotes bs t gi) :
    Release.BackendLaws gi Backend.product Backend.gas := by
  obtain ⟨_,_,hi⟩ := h
  exact hi.laws

theorem resolve (h : Attested bs) (t : Target) : ∃! gi, Denotes bs t gi := by
  obtain ⟨f,hf,ha⟩ := h
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨gi,hi,_⟩ := Input.resolve ha t
  have e : Denotes bs t gi := ⟨x,decode_iff.mp hx,hi⟩
  exact ⟨gi,e,fun _ hj => hj.unique e⟩

#assert_axioms Input.frame_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.Denotes.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.Denotes.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.Denotes.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Denotes.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Denotes.laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms resolve [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

