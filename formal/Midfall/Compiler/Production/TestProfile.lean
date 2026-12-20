import Midfall.Compiler.Production.Negative

/-! The public test profile uses only G2 bytes in the actual request and
a separate explicit test tag in the evidence. All obligations for the
model response are proved using the public test setup equations. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance testProfileG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance testProfileG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace PublicTest

open DeciderRequest (Model)
open Release (Pinned.Request)
variable {x : Ceremony.Input} {s : G2fold} {p : PairingProduct}
  {q : Release.Pinned.Request} {u : Ceremony.Point} {i : Option Nat}

def endpoint := "Midfall.CheckedGenerator.Backend.product / public test"

def record (frame : Bytes) : Option Report :=
  some ⟨.publicTest,endpoint,frame,some Ceremony.success⟩

def report (x : Ceremony.Input) : Option Report := record (compactLeaf x).attestation

def wide (x : Ceremony.Input) (i : Option Nat) : DeciderRequest.Input :=
  ⟨x.key,x.instances,i,x.tag,some (x.basis,x.point)⟩

def wideBytes (x : Ceremony.Input) (i : Option Nat) := DeciderRequest.encode (wide x i)

noncomputable def wideModel (x : Ceremony.Input) (i : Option Nat) (t : Decider.Target) (s : G2fold) :
    Model := ((wide x i).publicInput t x.basis x.point).model s

theorem report_eq (x : Ceremony.Input) : report x = record x.frame := by
  rw [report,Compact.Public.attestation,Compact.Public.frame_eq (compactLeaf x).sums_ok,compact_leaf]

theorem separate (x : Ceremony.Input) (name : String) (f : Option Bytes) :
    matchesReply .ceremony name f (report x) = false := by
  rw [report_eq,record]
  exact changed_origin (other := .publicTest) (by decide) _ rfl

theorem wide_input (x : Ceremony.Input) (i : Option Nat) :
    publicInput (wideBytes x i) = some x := by
  exact request_public.mpr ⟨wide x i,x.basis,x.point,rfl,rfl,rfl⟩

theorem wide_frame (x : Ceremony.Input) (i : Option Nat) :
    requestQuery (wideBytes x i) = some x.frame := by
  rw [request_frame,wide_input]
  rfl

theorem wide_denotes (hs : x.Represents s) (i : Option Nat) (t : Decider.Target) :
    DeciderRequest.Denotes (wideBytes x i) t (wideModel x i t s) :=
  ⟨wide x i,rfl,s,hs,rfl⟩

theorem wide_setup (hs : x.Represents s) (i : Option Nat) (t : Decider.Target) :
    Setup (wideModel x i t s) x :=
  setup (wide_denotes hs i t) (wide_input x i)

/-- A kernel proof of these facts upgrades the otherwise conditional
comparison, specifically in the concrete public test model. -/
structure Closed (x : Ceremony.Input) (s : G2fold) : Prop where
  point : x.Represents s
  typed : Ceremony.Denotes (Ceremony.encode x) (x.typed s)
  query : Ceremony.frameOf (Ceremony.encode x) = some x.frame
  measured : Measured Backend.product x.frame
  matched : matchesReply .publicTest endpoint (some x.frame) (report x) = true
  observed : Observed Backend.product (report x)
  represented : Represented (report x)
  coherent : Release.Coherent (x.typed s).input
  full : Full x

theorem closed (hs : x.Represents s)
    (hg : x.basis.foldl (· * ·) 1 = g1zGen)
    (hc : srsTauIsConsistent (P := pairingC) x.basis x.key.domain.getOmega s = true)
    (hf : Full x) : Closed x s := by
  have hm := of_consistent concrete hs hc
  refine ⟨hs,⟨x,s,Ceremony.decode_encode x,hs,rfl⟩,Ceremony.frame_encode,hm,
    ?_,?_,?_,coherent_of_answer hs hg hm,hf⟩
  · exact matches_iff.mpr ⟨x.frame,rfl,x.frame_size,by decide,report_eq x⟩
  · rw [report_eq,record]
    rintro _ h
    cases h
    exact hm.reply.symm
  · rw [report_eq,record]
    rintro _ h
    cases h
    exact ⟨s,(point_at x).trans hs⟩

theorem Closed.valid (h : Closed x s) :
    Backend.product x.frame = true ∧ x.frame.size = 768 ∧
      pairingOutput Backend.product x.frame = some Ceremony.success ∧ Ceremony.success.size = 32 :=
  ⟨h.measured.mathematical h.query,h.measured.size,h.measured.reply,Midfall.LoweringV2.wordToBytesBE_size _⟩

theorem Closed.external (h : Closed x s) (law : Law p) : Measured p x.frame :=
  of_consistent law h.point ((canonical_setup h.point).consistent h.measured)

theorem Closed.attested (h : Closed x s) :
    Ceremony.Attested (Ceremony.encode x) := h.measured.attested h.query

theorem Closed.wide_attested (h : Closed x s) (i : Option Nat) :
    DeciderRequest.Attested (wideBytes x i) :=
  (h.measured.request (wide_frame x i)).2

theorem Closed.wide_generate (h : Closed x s) (i : Option Nat) (t : Decider.Target) (fuel : Nat) :
    DeciderRequest.generate fuel (wideBytes x i) t =
      (Decider.generate fuel (wideModel x i t s) t).map (fun j => (some x.frame,j)) :=
  DeciderRequest.generate_eq (wide_denotes h.point i t) (request_query.mp (wide_frame x i)) h.valid.1 fuel

theorem Closed.wide_coherent (h : Closed x s) (i : Option Nat) (t : Decider.Target) :
    Release.Coherent (wideModel x i t s) :=
  ⟨h.coherent.sum,rfl,h.coherent.pairing⟩

theorem Closed.both (h : Closed x s) (i : Option Nat) (t : Decider.Target) :
    Joint Backend.product (Ceremony.encode x) (wideBytes x i) (x.typed s) (wideModel x i t s) := by
  have l := canonical_setup h.point
  have o := wide_setup h.point i t
  have ha : aligned (header x) (header x) = true :=
    aligned_iff.mpr ⟨h.full,h.full,le_rfl,rfl⟩
  exact ⟨h.typed,⟨x,x,Ceremony.decode_encode x,wide_input x i,l,o⟩,
    shared l o h.coherent (h.wide_coherent _ _) ha,
    ⟨x.frame,h.query,wide_frame _ _,h.measured⟩⟩

end PublicTest

#assert_axioms PublicTest.report_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.separate [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.wide_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.wide_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.wide_denotes [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.wide_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Closed.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Closed.external [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Closed.attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Closed.wide_attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Closed.wide_generate [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Closed.wide_coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Closed.both [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

