import Midfall.Compiler.Codegen.Manifest
import Midfall.Compiler.Codegen.Certificate
import Midfall.Compiler.Ceremony.Compile

/-! Public byte inputs and their semantic meanings. -/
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


/-- The ceremony theorem is conditional on an EIP pairing identity of
a public frame. No API takes a trusted success bit from the user. -/
def Job.Proviso (j : Job) : Prop := match j.profile with
  | .publicTest => True
  | .ceremony => Ceremony.Attested j.input

/-- Relate exact public inputs to the semantic input used by the proof.
A witness in `Prop` never materializes the ceremony scalar at runtime. -/
def Job.Denotes (j : Job) (x : Pinned.Request) : Prop := match j.profile with
  | .publicTest => Request.encode x = j.input
  | .ceremony => Ceremony.Denotes j.input x

def details (x : Pinned.Request) : Details :=
  ⟨x.key,x.basis.length,x.instances,x.tag⟩

def Job.inspect (j : Job) : Option (Details × Option Bytes) := match j.profile with
  | .publicTest => (Request.decode j.input).map fun q => (details q,none)
  | .ceremony => (Ceremony.decode j.input).map fun q =>
      (⟨q.key,q.basis.length,q.instances,q.tag⟩,some q.frame)

theorem Job.Denotes.unique (h : j.Denotes x) (h' : j.Denotes y) : x = y := by
  unfold Job.Denotes at h h'
  cases e : j.profile <;> rw [e] at h h'
  · exact Request.injective (h.trans h'.symm)
  · exact Ceremony.Denotes.functional h h'

theorem Job.inspected {d : Details} {frame : Option Bytes} (hp : j.Proviso)
    (hr : j.inspect = some (d,frame)) :
    ∃ x, j.Denotes x ∧ d = details x ∧
      match j.profile with
      | .publicTest => frame = none
      | .ceremony => Ceremony.frameOf j.input = frame ∧
          ∃ f, frame = some f ∧ f.size = 768 ∧ Backend.product f = true := by
  unfold Job.Proviso at hp
  unfold Job.inspect at hr
  unfold Job.Denotes
  cases h : j.profile with
  | publicTest =>
    rw [h] at hr
    obtain ⟨x,hx,e⟩ := Option.map_eq_some_iff.mp hr
    cases e
    exact ⟨x,Request.decode_iff.mp hx,rfl,rfl⟩
  | ceremony =>
    rw [h] at hr hp
    obtain ⟨q,hq,e⟩ := Option.map_eq_some_iff.mp hr
    cases e
    obtain ⟨x,hx,_⟩ := Ceremony.unique hp
    have ex : details x = ⟨q.key,q.basis.length,q.instances,q.tag⟩ := by
      obtain ⟨p,s,hd,_,rfl⟩ := hx
      cases Option.some.inj (hd.symm.trans hq)
      rfl
    have fr : Ceremony.frameOf j.input = some q.frame := by rw [Ceremony.frameOf,hq]; rfl
    obtain ⟨f,hf,valid⟩ := hp
    exact ⟨x,hx,ex.symm,fr,f,fr.symm.trans hf,Ceremony.frame_size hf,valid⟩


#assert_axioms Job.Denotes.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Job.inspected [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Codegen
