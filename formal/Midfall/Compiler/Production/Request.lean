import Midfall.Compiler.Production.Query
import Midfall.Compiler.DeciderRequest.Oracle
import Midfall.Compiler.Decider.Certificate

/-! The widened request. A public-point frame and the KZG setup are
recovered from the very bytes used to create the verifier. Both
the compact disposable profile and malformed inputs have no frame. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance requestG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance requestG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

variable {p : PairingProduct} {origin : Origin} {name : String}
  {entry : Option Report} {f : Option Bytes} {query : Bytes}
open DeciderRequest (Model)
open Decider (Build Target Files)
variable {bs : Bytes} {t : Target} {fuel maxK : Nat} {job : Build}
  {files : Files} {gi : Model} {q : Ceremony.Input}

/-- Projection onto the public data of the KZG consistency equation. -/
def publicInput (bs : Bytes) : Option Ceremony.Input := do
  let q ← DeciderRequest.decode bs
  let (xs,u) ← q.setup
  return (q.publicInput .qvm xs u).ceremony

def requestQuery (bs : Bytes) : Option Bytes := (DeciderRequest.frameOf bs).join

theorem request_frame :
    requestQuery bs = (publicInput bs).map Ceremony.Input.frame := by
  unfold requestQuery publicInput DeciderRequest.frameOf
  cases hd : DeciderRequest.decode bs with
  | none => rfl
  | some z =>
    simp only [Option.map_some,Option.join_some,Option.bind_eq_bind,Option.bind_some]
    cases hs : z.setup with
    | none => exact DeciderRequest.Input.frame_test hs
    | some a =>
      rcases a with ⟨xs,u⟩
      rw [DeciderRequest.Input.frame_public hs .qvm,Compact.Public.attestation,
        Compact.Public.frame_eq (z.publicInput .qvm xs u).sums_ok]
      rfl

theorem request_query :
    requestQuery bs = some query ↔ DeciderRequest.frameOf bs = some (some query) := by
  unfold requestQuery
  cases DeciderRequest.frameOf bs <;> simp

theorem request_public :
    publicInput bs = some q ↔
      ∃ z xs u, DeciderRequest.encode z = bs ∧ z.setup = some (xs,u) ∧
        (z.publicInput .qvm xs u).ceremony = q := by
  constructor
  · intro h
    obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨xs,u⟩,hu,he⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨z,xs,u,DeciderRequest.decode_iff.mp hz,hu,Option.some.inj he⟩
  · rintro ⟨z,xs,u,rfl,hu,rfl⟩
    simp [publicInput,hu]

theorem Measured.request (h : Measured p query) (hf : requestQuery bs = some query) :
    Backend.product query = true ∧ DeciderRequest.Attested bs := by
  obtain ⟨x,hq⟩ := DeciderRequest.ceremony_frame (request_query.mp hf)
  have hp := h.mathematical hq
  exact ⟨hp,some query,request_query.mp hf,hp⟩

/-- Directly bind all setup data, including the domain setting the
weights, with no dependence on an SRS digest or its injectivity. -/
structure Setup (gi : Model) (x : Ceremony.Input) : Prop where
  key : gi.vk = x.key
  basis : gi.srs.gLagrange = x.basis
  generator : gi.srs.g2 = g2foldExp 1
  point : x.Represents gi.srs.sG2
  encoding : gi.encG2 = g2foldToEip
  instances : gi.cfg.numInstances = x.instances

theorem setup (hd : DeciderRequest.Denotes bs t gi) (hp : publicInput bs = some q) :
    Setup gi q := by
  obtain ⟨x,hx,hi⟩ := hd
  obtain ⟨z,xs,u,hz,hu,rfl⟩ := request_public.mp hp
  cases DeciderRequest.injective (hx.trans hz.symm)
  rw [DeciderRequest.Input.Denotes,hu] at hi
  obtain ⟨s,hp,rfl⟩ := hi
  exact ⟨rfl,rfl,rfl,hp,rfl,rfl⟩

theorem request_laws (hd : DeciderRequest.Denotes bs t gi) (law : Law p) :
    Release.BackendLaws gi p Backend.gas := by
  obtain ⟨z,_,hi⟩ := hd
  unfold DeciderRequest.Input.Denotes at hi
  split at hi
  · subst gi
    exact ⟨law.holds,Backend.codec,Backend.functional⟩
  · obtain ⟨_,_,rfl⟩ := hi
    exact ⟨law.holds,Backend.codec,Backend.functional⟩

theorem Setup.point_bytes (k : Setup gi q) :
    bytesSlice q.frame 512 256 = gi.encG2 gi.srs.sG2 := by
  rw [point_at,k.encoding]
  exact k.point

theorem Setup.consistent (k : Setup gi q) (h : Measured p q.frame) :
    srsTauIsConsistent (P := pairingC) gi.srs.gLagrange gi.vk.domain.getOmega gi.srs.sG2 = true := by
  obtain ⟨s,⟨hs,hτ⟩,_⟩ := h.consistent
  rw [k.basis,k.key,Ceremony.Input.unique k.point hs]
  exact hτ

/-- The checked files, request, measured query, algebraic coherence
and source specification use a single typed input and implementation. -/
structure Widened (p : PairingProduct) (fuel : Nat) (bs : Bytes) (t : Target)
    (gi : Model) (job : Build) : Prop where
  certified : DeciderRequest.Certified fuel bs t gi job
  correct : Decider.Correct gi t job
  attestation : ∃ q, publicInput bs = some q ∧ requestQuery bs = some q.frame ∧
    Setup gi q ∧ Measured p q.frame
  laws : Release.BackendLaws gi p Backend.gas

theorem widened (c : DeciderRequest.Certified fuel bs t gi job)
    (hf : requestQuery bs = some query) (hm : Measured p query) :
    Widened p fuel bs t gi job := by
  have hp := hf
  rw [request_frame] at hp
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hp
  exact ⟨c,(Decider.certified_compiler c.generated).2,⟨x,hx,hf,setup c.denotes hx,hm⟩,
    request_laws c.denotes hm.law⟩

theorem request_of_measured (ok : DeciderRequest.check fuel bs t files = true)
    (hf : requestQuery bs = some query) (hm : Measured p query) :
    ∃! z : Model × Build, Widened p fuel bs t z.1 z.2 ∧ z.2.files = files := by
  obtain ⟨gi,⟨_,_,job,c,e⟩,_⟩ := DeciderRequest.checked ok (hm.request hf).2
  refine ⟨(gi,job),⟨widened c hf hm,e⟩,?_⟩
  rintro ⟨gj,j'⟩ ⟨h,_⟩
  have eq := h.certified.denotes.unique c.denotes
  change gj = gi at eq
  subst gj
  exact Prod.ext rfl (Option.some.inj (h.certified.generated.symm.trans c.generated))

theorem request (ok : DeciderRequest.check fuel bs t files = true)
    (h : matchesReply origin name (requestQuery bs) entry = true)
    (law : Law p) (ho : Observed p entry) (hr : Represented entry) :
    ∃! z : Model × Build, Widened p fuel bs t z.1 z.2 ∧ z.2.files = files := by
  obtain ⟨q,hf,hm⟩ := measured h law ho hr
  exact request_of_measured ok hf hm

theorem request_mathematical (ok : DeciderRequest.check fuel bs t files = true)
    (hf : requestQuery bs = some query) (hp : Backend.product query = true) :
    ∃! z : Model × Build, Widened Backend.product fuel bs t z.1 z.2 ∧ z.2.files = files := by
  have hx := hf
  rw [request_frame] at hx
  obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp hx
  exact request_of_measured ok hf (of_mathematical (q := q) hp)

#assert_axioms request_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms request_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms request_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms Measured.request [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms request_laws [propext, Classical.choice, Quot.sound] native []
#assert_axioms Setup.point_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Setup.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms widened [propext, Classical.choice, Quot.sound] native []
#assert_axioms request_of_measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms request [propext, Classical.choice, Quot.sound] native []
#assert_axioms request_mathematical [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

