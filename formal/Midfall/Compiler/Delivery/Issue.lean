import Midfall.Compiler.Delivery.Report

/-! A single decode, bounded compilation, and exact comparison of every file. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Delivery

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Generator.QuotientBlocks
open Midfall.Instances Midfall.Yul
open Lean (Json toJson)
open Decider (Build Target Files)
open DeciderRequest (Model Input Certified Positive)
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


/-- Diagnostic views are recomputed, never deserialized as hypotheses. -/
structure Receipt where
  input : Bytes
  files : Files
  runtime : Bytes
  manifest : Bytes
  assembly : Bytes
  pairing : Option Bytes
  deriving DecidableEq

variable {j : Job} {job : Build} {q : Input} {f : Option Bytes} {x y : Receipt}
  {gi : DeciderRequest.Model}

def Job.issue (j : Job) : Option Receipt := do
  let q ← DeciderRequest.decode j.input
  if q.key.domain.k ≤ j.maxK ∧ q.setup.isSome = j.profile.frame then
    let (f,a) ← q.generate j.fuel j.target
    if a.files.evaluator = j.evaluator ∧ f.isSome = j.profile.frame then
      let summary ← Report.manifest j q a
      let inspection ← Report.inspection a
      some ⟨j.input,a.files,a.out.out.plan.vk.runtimeBytes,summary,inspection,f⟩
    else none
  else none

def Receipt.check (j : Job) (x : Receipt) : Bool := decide (j.issue = some x)

structure Issued (j : Job) (x : Receipt) (q : Input) (a : Build) : Prop where
  request : DeciderRequest.encode q = j.input
  size : q.key.domain.k ≤ j.maxK
  profile : q.setup.isSome = j.profile.frame
  compiled : q.generate j.fuel j.target = some (x.pairing,a)
  pin : a.files.evaluator = j.evaluator
  kind : x.pairing.isSome = j.profile.frame
  input : x.input = j.input
  source : a.files = x.files
  key : x.runtime = a.out.out.plan.vk.runtimeBytes
  manifest : Report.manifest j q a = some x.manifest
  inspection : Report.inspection a = some x.assembly

theorem issue_iff : j.issue = some x ↔ ∃ q a, Issued j x q a := by
  constructor
  · intro h
    obtain ⟨q,hq,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i hsize
      obtain ⟨⟨f,a⟩,ha,h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      split at h
      · rename_i hp
        obtain ⟨m,hm,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        exact ⟨q,a,DeciderRequest.decode_iff.mp hq,hsize.1,hsize.2,ha,hp.1,hp.2,rfl,rfl,rfl,hm,hi⟩
      · contradiction
    · contradiction
  · rintro ⟨q,a,h⟩
    simp only [Job.issue,DeciderRequest.decode_iff.mpr h.request,Option.bind_eq_bind,Option.bind_some,
      ite_eq_left (And.intro h.size h.profile),h.compiled,ite_eq_left (And.intro h.pin h.kind),
      h.manifest,h.inspection]
    rw [←h.input,h.source,←h.key]

theorem Issued.bounded (h : Issued j x q job) :
    DeciderRequest.bounded j.maxK j.fuel j.input j.target = some (x.pairing,job) :=
  DeciderRequest.bounded_iff.mpr ⟨q,h.request,h.size,h.compiled⟩

theorem Issued.frame (h : Issued j x q job) :
    DeciderRequest.frameOf x.input = some x.pairing := by
  rw [h.input]
  exact DeciderRequest.generated_frame (DeciderRequest.bounded_ok h.bounded)

theorem Receipt.issued : check j x = true ↔ ∃ q a, Issued j x q a := by
  rw [check,decide_eq_true_eq,issue_iff]

theorem Receipt.exact_bytes (h : j.issue = some x) : check j y = true ↔ y = x := by
  simp [check,h,eq_comm]


#assert_axioms issue_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Issued.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Issued.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.issued [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.exact_bytes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Delivery
