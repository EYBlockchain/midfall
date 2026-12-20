import Midfall.Compiler.Codegen.Evidence
import Midfall.Compiler.Ceremony.Complete

/-! A single byte-oriented certificate for QVM and both Direct lowerings. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Codegen

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Generator.QuotientBlocks
open Release (Artifact Files)
open Lean (Json toJson)

open Midfall.Yul Midfall.Instances Midfall.Assumptions YulSemantics.EVM
open Solidity (Mode Context Exact fresh)
open Scope.Lookup (Run Deployment Initialized)
open Release
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))



variable {j : Job} {a : Artifact} {b : Receipt} {x y : Pinned.Request}
  {W : ExecEnv} {addr : U256} {C : Context} {args : Bytes} {bid : U256}


def Job.compile (j : Job) : Option Artifact :=
  match j.profile with
  | .publicTest =>
    (Request.decode j.input).bind fun q => Codegen.generate j.fuel q.input j.target
  | .ceremony =>
    match j.target with
    | .qvm => Ceremony.generate j.fuel j.input .qvm
    | .direct => Ceremony.generate j.fuel j.input .direct
    | .optimized opts => Ceremony.generateOptimized j.fuel j.input opts

theorem Job.compile_eq (hp : j.Proviso) (hx : j.Denotes x) :
    j.compile = Codegen.generate j.fuel x.input j.target := by
  unfold Job.compile
  unfold Job.Proviso at hp
  unfold Job.Denotes at hx
  cases h : j.profile with
  | publicTest =>
    rw [h] at hx
    rw [Request.decode_iff.mpr hx]
    rfl
  | ceremony =>
    rw [h] at hp hx
    cases j.target with
    | qvm => exact Ceremony.generate_eq (m := .qvm) (fuel := j.fuel) hp hx
    | direct => exact Ceremony.generate_eq (m := .direct) (fuel := j.fuel) hp hx
    | optimized opts =>
      exact Ceremony.generateOptimized_eq (opts := opts) (fuel := j.fuel) hp hx

def Job.issue (j : Job) : Option Receipt := do
  let (d,f) ← j.inspect
  let a ← j.compile
  bundle j d a f

def Receipt.check (j : Job) (b : Receipt) : Bool := decide (j.issue = some b)

theorem issue_ok (hp : j.Proviso) (h : j.issue = some b) :
    ∃ x a, Evidence j b x a := by
  obtain ⟨⟨d,f⟩,hr,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,ha,hb⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hx,rfl,hf⟩ := Job.inspected hp hr
  rw [Job.compile_eq hp hx] at ha
  obtain ⟨hi,hs,hrun,hm,hi',hf'⟩ := bundled.mp hb
  have hc := certified_compiler ha
  exact ⟨x,a,hi,hx,by unfold Frame; rw [hf']; exact hf,ha,hs,hrun,hm,hi',hc.1,hc.2⟩

theorem Receipt.sound (hp : j.Proviso) (ok : Receipt.check j b = true) :
    ∃! p : Pinned.Request × Artifact, Evidence j b p.1 p.2 := by
  obtain ⟨x,a,h⟩ := issue_ok hp (of_decide_eq_true ok)
  exact ⟨(x,a),h,fun _ h' => Prod.ext (h'.unique h).1 (h'.unique h).2⟩

theorem Receipt.exact_bytes {c : Receipt} (h : j.issue = some b) :
    Receipt.check j c = true ↔ c = b := by
  simp [Receipt.check,h,eq_comm]

/-- In the public test format the request includes the public exponent.
No external pairing hypothesis remains. -/
theorem Receipt.publicTest (h : j.profile = .publicTest) (ok : Receipt.check j b = true) :
    ∃! p : Pinned.Request × Artifact, Evidence j b p.1 p.2 :=
  Receipt.sound (by unfold Job.Proviso; rw [h]; trivial) ok

/-- The public ceremony format contains only curve points. The premise
is the mathematical pairing identity on the exact exported query. -/
theorem Receipt.ceremony {f : Bytes} (h : j.profile = .ceremony)
    (ok : Receipt.check j b = true) (hf : b.pairing = some f)
    (valid : Backend.product f = true) :
    ∃! p : Pinned.Request × Artifact, Evidence j b p.1 p.2 := by
  apply Receipt.sound _ ok
  unfold Job.Proviso
  rw [h]
  have hi : j.issue = some b := of_decide_eq_true ok
  obtain ⟨⟨d,w⟩,hr,hb⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨a,_,hb⟩ := Option.bind_eq_some_iff.mp hb
  obtain ⟨_,_,_,_,_,hw⟩ := bundled.mp hb
  unfold Job.inspect at hr
  rw [h] at hr
  obtain ⟨p,hd,e⟩ := Option.map_eq_some_iff.mp hr
  cases e
  refine ⟨f,?_,valid⟩
  rw [Ceremony.frameOf,hd,←hf,hw]
  rfl


#assert_axioms Job.compile_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms issue_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.exact_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.publicTest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Receipt.ceremony [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Codegen
