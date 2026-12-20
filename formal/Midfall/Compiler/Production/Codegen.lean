import Midfall.Compiler.Production.Query
import Midfall.Compiler.Codegen.Receipt

/-! The base receipt consumer. First bind the recorded frame without
assuming consistency. Then establish the named external semantics
for QVM, literal Direct and optimized Direct. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
local instance codegenG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance codegenG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

variable {p : PairingProduct} {origin : Origin} {name : String}
  {entry : Option Report} {f : Option Bytes} {query : Bytes}
open YulSemantics.EVM
open Scope.Lookup (Run Deployment Initialized)
open Solidity (Context Exact fresh)
open Release (Pinned.Request Artifact)

variable {j : Codegen.Job} {b : Codegen.Receipt} {x : Release.Pinned.Request} {a : Artifact}
  {W : ExecEnv} {addr : U256} {C : Context} {args : Bytes} {bid : U256}

/-- No pairing, representation or compiler-success premise is needed
to recover the query printed by this particular receipt. -/
theorem codegen_frame (ok : Codegen.Receipt.check j b = true)
    (hf : b.pairing = some query) :
    j.profile = .ceremony ∧ Ceremony.frameOf j.input = some query := by
  have hi : j.issue = some b := of_decide_eq_true ok
  obtain ⟨⟨d,w⟩,hr,hb⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨a,_,hb⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨_,_,_,_,_,hw⟩ := Codegen.bundled.mp hb
  unfold Codegen.Job.inspect at hr
  cases h : j.profile with
  | publicTest =>
    rw [h] at hr
    obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp hr
    cases e
    rw [hw] at hf
    contradiction
  | ceremony =>
    rw [h] at hr
    obtain ⟨_,hd,e⟩ := Option.map_eq_some_iff.mp hr
    cases e
    exact ⟨rfl,(congrArg (Option.map Ceremony.Input.frame) hd).trans (hw.symm.trans hf)⟩

/-- All operands refer to the exact checked input and exact source bytes. -/
structure Base (p : PairingProduct) (j : Codegen.Job) (b : Codegen.Receipt)
    (x : Release.Pinned.Request) (a : Artifact) : Prop where
  evidence : Codegen.Evidence j b x a
  profile : j.profile = .ceremony
  denotes : Ceremony.Denotes j.input x
  query : ∃ q, b.pairing = some q ∧ Ceremony.frameOf j.input = some q ∧ Measured p q
  laws : Release.BackendLaws x.input p Backend.gas

theorem base_of_measured (ok : Codegen.Receipt.check j b = true)
    (hf : b.pairing = some query) (hm : Measured p query) :
    ∃! z : Release.Pinned.Request × Artifact, Base p j b z.1 z.2 := by
  obtain ⟨h,hq⟩ := codegen_frame ok hf
  obtain ⟨z,he,hu⟩ := Codegen.Receipt.ceremony h ok hf (hm.mathematical hq)
  have hd := he.meaning
  rw [Codegen.Job.Denotes,h] at hd
  exact ⟨z,⟨he,h,hd,⟨_,hf,hq,hm⟩,hm.law.holds,Backend.codec,Backend.functional⟩,
    fun _ ht => hu _ ht.evidence⟩

/-- External result. The operation named by `name` is tied to `p`
by the observation for this exact query. -/
theorem codegen (ok : Codegen.Receipt.check j b = true)
    (h : matchesReply origin name b.pairing entry = true)
    (law : Law p) (ho : Observed p entry) (hr : Represented entry) :
    ∃! z : Release.Pinned.Request × Artifact, Base p j b z.1 z.2 := by
  obtain ⟨q,hf,hm⟩ := measured h law ho hr
  exact base_of_measured ok hf hm

/-- Mathematical case. Only the equation on the exported query is needed. -/
theorem codegen_mathematical (ok : Codegen.Receipt.check j b = true)
    (hf : b.pairing = some query) (hp : Backend.product query = true) :
    ∃! z : Release.Pinned.Request × Artifact, Base Backend.product j b z.1 z.2 := by
  obtain ⟨q,_,rfl⟩ := Option.map_eq_some_iff.mp (codegen_frame ok hf).2
  exact base_of_measured ok hf (of_mathematical (q := q) hp)

theorem Base.api (h : Base p j b x a) :
    Scope.SourceAPI x.input a.out b.files p Backend.gas := by
  rw [h.evidence.sources]
  exact h.evidence.certificate.source h.laws

theorem Base.after (h : Base p j b x a)
    (hi : Initialized b.files p Backend.gas W addr args bid C) :
    Deployment x.input a.out b.files p Backend.gas W addr args bid C ∧
      Codegen.Execution x.input a p Backend.gas C := by
  rw [h.evidence.sources] at hi ⊢
  exact Codegen.installed h.evidence.generated h.laws hi

theorem Base.native (h : Base p j b x a)
    (hi : Initialized b.files p Backend.gas W addr args bid C) :
    (∀ π u, u.size = x.instances →
      (x.verify π u = .ok () ↔ ∃ cd, a.encode x.input π u = .ok cd ∧
        Codegen.Accepts p Backend.gas b.files.1 C cd)) ∧
    (∀ cd, Codegen.Accepts p Backend.gas b.files.1 C cd ↔
      ∃ π u, u.size = x.instances ∧ a.encode x.input π u = .ok cd ∧
        x.verify π u = .ok ()) ∧
    (∀ π u cd, a.encode x.input π u = .ok cd → Exact (fresh C.world cd)
      (Run (callsOf p) Backend.gas b.files.1 C cd) (x.verify π u = .ok ())) := by
  have e := (h.after hi).2
  rw [h.evidence.sources]
  exact ⟨e.native,e.caller,e.encoded⟩

theorem Base.start (h : Base p j b x a) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    let ctx := Constructor.context a.out W addr
    Deployment x.input a.out b.files p Backend.gas W addr
      (wordToBytesBE addr) a.out.out.model.buildId ctx ∧
    Codegen.Execution x.input a p Backend.gas ctx := by
  rw [h.evidence.sources]
  exact Codegen.deploy h.evidence.generated h.laws hw ha

theorem codegen_start (ok : Codegen.Receipt.check j b = true)
    (h : matchesReply origin name b.pairing entry = true)
    (law : Law p) (ho : Observed p entry) (hr : Represented entry)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃ x a C, Base p j b x a ∧
      Deployment x.input a.out b.files p Backend.gas W addr
        (wordToBytesBE addr) a.out.out.model.buildId C ∧
      Codegen.Execution x.input a p Backend.gas C := by
  obtain ⟨_,he,_⟩ := codegen ok h law ho hr
  exact ⟨_,_,_,he,he.start hw ha⟩

#assert_axioms codegen_frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms base_of_measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms codegen [propext, Classical.choice, Quot.sound] native []
#assert_axioms codegen_mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Base.api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Base.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Base.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms Base.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms codegen_start [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

