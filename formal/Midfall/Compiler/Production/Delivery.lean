import Midfall.Compiler.Production.Request
import Midfall.Compiler.Delivery.Receipt

/-! Install the exact delivered source bundle, including its checked external
evaluator where selected, with the same pairing implementation used for
the public attestation. The common gas operation is the unmetered model. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance deliveryG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance deliveryG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

variable {p : PairingProduct} {origin : Origin} {name : String}
  {entry : Option Report} {f : Option Bytes} {query : Bytes}
open DeciderRequest (Model)
open Decider (Build Target Files)
variable {bs : Bytes} {t : Target} {fuel maxK : Nat} {job : Build}
  {files : Files} {gi : Model} {q : Ceremony.Input}
open YulSemantics.EVM
open Decider (Context Site Initialized Execution Run Accepts)
open Solidity (Exact fresh)
variable {W : ExecEnv} {addr : U256} {C : Context} {args : Bytes} {site : Site}
  {j : Delivery.Job} {b : Delivery.Receipt}

theorem Widened.api (h : Widened p fuel bs t gi job) :
    Decider.Callee gi job.bundle t.pin job.files.evaluator ∧
      ∃ v, Decider.Shell.Checked t.pin job.files.verifier v ∧
        Decider.SourceAPI gi t job v p Backend.gas := by
  obtain ⟨v,hv,_,hc⟩ := h.correct.source
  exact ⟨h.correct.callee,v,hv,hc h.laws (Decider.can_sample _ _)⟩

theorem Widened.after (h : Widened p fuel bs t gi job)
    (hi : Initialized p Backend.gas job.files W addr args C) :
    Execution gi job p Backend.gas C :=
  Decider.after h.certified.generated h.laws (Decider.can_sample _ _) hi

theorem Widened.start (h : Widened p fuel bs t gi job)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : t.pin = Site.pin site) :
    ∃ C, Initialized p Backend.gas job.files (Site.put site W) addr
      (Decider.Deploy.encode addr (Site.account site)) C ∧
      Execution gi job p Backend.gas C :=
  Decider.start h.certified.generated h.laws (Decider.can_sample _ _) hw ha ready hp

theorem request_start (ok : DeciderRequest.check fuel bs t files = true)
    (h : matchesReply origin name (requestQuery bs) entry = true)
    (law : Law p) (ho : Observed p entry) (hr : Represented entry)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : t.pin = Site.pin site) :
    ∃ gi job C, Widened p fuel bs t gi job ∧ job.files = files ∧
      Initialized p Backend.gas files (Site.put site W) addr
        (Decider.Deploy.encode addr (Site.account site)) C ∧
      Execution gi job p Backend.gas C := by
  obtain ⟨_,⟨he,rfl⟩,_⟩ := request ok h law ho hr
  obtain ⟨C,hi,hrun⟩ := he.start hw ha ready hp
  exact ⟨_,_,C,he,rfl,hi,hrun⟩

theorem delivery_frame (ok : Delivery.Receipt.check j b = true)
    (hf : b.pairing = some query) :
    j.profile = .ceremony ∧ requestQuery j.input = some query := by
  obtain ⟨_,_,hi⟩ := Delivery.Receipt.issued.mp ok
  have hg := hi.frame
  rw [hi.input,hf] at hg
  refine ⟨?_,request_query.mpr hg⟩
  have hp := hi.kind
  rw [hf] at hp
  cases hv : j.profile with
  | publicTest => rw [hv] at hp; cases hp
  | ceremony => rfl

structure Delivered (p : PairingProduct) (j : Delivery.Job) (b : Delivery.Receipt)
    (gi : Model) (a : Build) : Prop where
  evidence : Delivery.Evidence j b gi a
  profile : j.profile = .ceremony
  receipt : b.pairing = requestQuery j.input
  verified : Widened p j.fuel j.input j.target gi a

theorem delivery_of_measured (ok : Delivery.Receipt.check j b = true)
    (hf : b.pairing = some query) (hm : Measured p query) :
    ∃! z : Model × Build, Delivered p j b z.1 z.2 := by
  obtain ⟨k,hq⟩ := delivery_frame ok hf
  obtain ⟨_,_,z,he,hu⟩ := Delivery.Receipt.ceremony ok hf (hm.request hq).1
  exact ⟨z,⟨he,k,hf.trans hq.symm,widened he.certified hq hm⟩,fun _ ht => hu _ ht.evidence⟩

theorem delivery (ok : Delivery.Receipt.check j b = true)
    (h : matchesReply origin name b.pairing entry = true)
    (law : Law p) (ho : Observed p entry) (hr : Represented entry) :
    ∃! z : Model × Build, Delivered p j b z.1 z.2 := by
  obtain ⟨q,hf,hm⟩ := measured h law ho hr
  exact delivery_of_measured ok hf hm

theorem delivery_mathematical (ok : Delivery.Receipt.check j b = true)
    (hf : b.pairing = some query) (hp : Backend.product query = true) :
    ∃! z : Model × Build, Delivered Backend.product j b z.1 z.2 := by
  have hx := (delivery_frame ok hf).2
  rw [request_frame] at hx
  obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp hx
  exact delivery_of_measured ok hf (of_mathematical (q := q) hp)

theorem Delivered.callee (h : Delivered p j b gi job) :
    b.files.evaluator = j.evaluator ∧
      Decider.Shell.detect b.files.verifier = j.target.pin ∧
      Decider.Callee gi job.bundle j.target.pin b.files.evaluator := by
  obtain ⟨_,hi⟩ := h.evidence.issued
  rw [←hi.source]
  exact ⟨hi.pin,h.verified.correct.pin,h.verified.api.1⟩

theorem Delivered.after (h : Delivered p j b gi job)
    (hi : Initialized p Backend.gas b.files W addr args C) :
    Execution gi job p Backend.gas C := by
  rw [←h.evidence.files.1] at hi
  exact h.verified.after hi

theorem Delivered.native (h : Delivered p j b gi job)
    (hi : Initialized p Backend.gas b.files W addr args C) :
    (∀ π u, u.size = gi.cfg.numInstances →
      (Decider.verify gi π u = .ok () ↔ ∃ cd, job.encode gi π u = .ok cd ∧
        Accepts p Backend.gas b.files C cd)) ∧
    (∀ cd, Accepts p Backend.gas b.files C cd ↔
      ∃ π u, u.size = gi.cfg.numInstances ∧ job.encode gi π u = .ok cd ∧
        Decider.verify gi π u = .ok ()) ∧
    (∀ π u cd, job.encode gi π u = .ok cd → Exact (fresh C.world cd)
      (Run p Backend.gas b.files C cd) (Decider.verify gi π u = .ok ())) := by
  have e := h.after hi
  rw [←h.evidence.files.1]
  exact ⟨e.native,e.caller,e.encoded⟩

theorem Delivered.start (h : Delivered p j b gi job)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : j.target.pin = Site.pin site) :
    ∃ C, Initialized p Backend.gas b.files (Site.put site W) addr
      (Decider.Deploy.encode addr (Site.account site)) C ∧
      Execution gi job p Backend.gas C := by
  rw [←h.evidence.files.1]
  exact h.verified.start hw ha ready hp

/-- A single external operation appears in the response premise,
constructor execution and every source observation. `hp` is the exact
evaluator pin including hash and size, absent for all inline variants. -/
theorem delivery_start (ok : Delivery.Receipt.check j b = true)
    (h : matchesReply origin name b.pairing entry = true)
    (law : Law p) (ho : Observed p entry) (hr : Represented entry)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : j.target.pin = Site.pin site) :
    ∃ gi job C, Delivered p j b gi job ∧ job.files = b.files ∧
      Initialized p Backend.gas b.files (Site.put site W) addr
        (Decider.Deploy.encode addr (Site.account site)) C ∧
      Execution gi job p Backend.gas C := by
  obtain ⟨_,he,_⟩ := delivery ok h law ho hr
  obtain ⟨C,hi,hrun⟩ := he.start hw ha ready hp
  exact ⟨_,_,C,he,he.evidence.files.1,hi,hrun⟩

#assert_axioms Widened.api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Widened.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Widened.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms request_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms delivery_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms delivery_of_measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms delivery [propext, Classical.choice, Quot.sound] native []
#assert_axioms delivery_mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Delivered.callee [propext, Classical.choice, Quot.sound] native []
#assert_axioms Delivered.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Delivered.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Delivered.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms delivery_start [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

