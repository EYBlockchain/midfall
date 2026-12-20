import Midfall.Compiler.Delivery.Issue
import Midfall.Compiler.DeciderRequest.Bootstrap

/-! Attestation, exact file consumer and two-pass evaluator binding. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Delivery

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Generator.QuotientBlocks
open Midfall.Instances Midfall.Yul
open Lean (Json toJson)
open Decider (Build Target Files)
open DeciderRequest (Input Positive)
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

variable {j : Job} {job : Build} {q : Input} {f : Option Bytes} {x y : Receipt}
  {gi : DeciderRequest.Model}

open DeciderRequest
open DeciderRequest.Bootstrap (target preview finalize TwoPass)

/-- The serialized setup, input dimensions, exact files and operational
result all describe one typed build. -/
structure Evidence (j : Job) (x : Receipt) (gi : DeciderRequest.Model) (a : Build) : Prop where
  issued : ∃ q, Issued j x q a
  certified : DeciderRequest.Certified j.fuel j.input j.target gi a
  bounded : gi.vk.domain.k ≤ j.maxK
  correct : Decider.Correct gi j.target a

theorem Evidence.unique {gi' : DeciderRequest.Model} {other : Build}
    (h : Evidence j x gi job) (k : Evidence j x gi' other) : gi = gi' ∧ job = other := by
  have eq := h.certified.denotes.unique k.certified.denotes
  subst gi'
  exact ⟨rfl,Option.some.inj (h.certified.generated.symm.trans k.certified.generated)⟩

theorem Receipt.sound (h : check j x = true) (ha : Positive x.pairing) :
    ∃! pair : DeciderRequest.Model × Build, Evidence j x pair.1 pair.2 := by
  obtain ⟨q,a,hi⟩ := issued.mp h
  obtain ⟨gi,⟨hc,hb⟩,_⟩ := DeciderRequest.bounded_correct hi.bounded ha
  have he : Evidence j x gi a :=
    ⟨⟨q,hi⟩,hc,hb,(Decider.certified_compiler hc.generated).2⟩
  exact ⟨(gi,a),he,fun _ hk => Prod.ext (hk.unique he).1 (hk.unique he).2⟩

theorem Receipt.test (hp : j.profile = .publicTest) (h : check j x = true) :
    ∃! pair : DeciderRequest.Model × Build, Evidence j x pair.1 pair.2 := by
  obtain ⟨q,a,hi⟩ := issued.mp h
  have hn := hi.kind
  rw [hp] at hn
  apply sound h
  cases hx : x.pairing with
  | none => trivial
  | some _ => rw [hx] at hn; cases hn

theorem Receipt.ceremony {frame : Bytes}
    (h : check j x = true) (he : x.pairing = some frame)
    (ht : Backend.product frame = true) :
    j.profile = .ceremony ∧ DeciderRequest.frameOf j.input = some (some frame) ∧
    (∃! pair : DeciderRequest.Model × Build, Evidence j x pair.1 pair.2) := by
  obtain ⟨q,a,hi⟩ := issued.mp h
  have hf := hi.frame
  rw [hi.input,he] at hf
  refine ⟨?_,hf,sound h (by rw [he]; exact ht)⟩
  have hp := hi.kind
  rw [he] at hp
  cases eq : j.profile with
  | publicTest => rw [eq] at hp; cases hp
  | ceremony => rfl

theorem Evidence.files (h : Evidence j x gi job) :
    job.files = x.files ∧ Decider.check j.fuel gi j.target x.files = true ∧
      DeciderRequest.check j.fuel j.input j.target x.files = true := by
  obtain ⟨q,hi⟩ := h.issued
  exact ⟨hi.source,Decider.check_iff.mpr ⟨_,h.certified.generated,hi.source⟩,
    (h.certified.exact_files _).mpr hi.source.symm⟩

theorem Issued.bootstrap {runtime source : Bytes}
    (h : Issued j x q job) (ht : j.target = target runtime)
    (he : j.evaluator = some source) :
    finalize j.maxK j.fuel j.input source runtime = some (x.pairing,job) :=
  Bootstrap.finalize_iff.mpr ⟨ht ▸ h.bounded,h.pin.trans he⟩

theorem Evidence.two_pass {runtime source : Bytes} (h : Evidence j x gi job)
    (ht : j.target = target runtime) (he : j.evaluator = some source)
    (hp : preview j.maxK j.fuel j.input = some (f,source)) :
    f = x.pairing ∧ ∃ first gi',
      TwoPass j.maxK j.fuel j.input source runtime x.pairing first job gi' gi := by
  obtain ⟨q,hi⟩ := h.issued
  obtain ⟨g,hg,ha⟩ := h.certified.attested
  have hf := hi.frame
  rw [hi.input] at hf
  cases Option.some.inj (hg.symm.trans hf)
  obtain ⟨eq,first,gi',gj,pass⟩ := Bootstrap.two_pass hp (hi.bootstrap ht he) ha
  have hd := h.certified.denotes
  rw [ht] at hd
  have same := pass.finalBuild.denotes.unique hd
  subst gj
  exact ⟨eq,first,gi',pass⟩


#assert_axioms Evidence.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.ceremony [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evidence.files [propext, Classical.choice, Quot.sound] native []
#assert_axioms Issued.bootstrap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evidence.two_pass [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Delivery
