import Midfall.Compiler.Coverage.Domain
import Midfall.Compiler.DeciderRequest.Correct

/-! Derive both typed requests and their pairing provisos from public input equations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}


theorem Setup.consistent (h : Setup vk xs s) :
    srsTauIsConsistent (P := pairingC) xs vk.domain.getOmega s = true := by
  apply (decideBool_eq_true_iff _).mpr
  exact congrArg Additive.toMul h.equation

theorem BaseAdvertised.coherent (h : BaseAdvertised c x) : Coherent x.input :=
  ⟨h.setup.sum,rfl,h.setup.equation⟩

def disclosed (x : Pinned.Request) (c : Codegen.Target) (fuel : Nat) : Codegen.Job :=
  ⟨.publicTest,c,fuel,Request.encode x⟩

def pointInput (x : Pinned.Request) (p : Ceremony.Point) : Ceremony.Input :=
  ⟨x.key,x.basis,p,x.instances,x.tag⟩

def publicPoint (x : Pinned.Request) (p : Ceremony.Point) (c : Codegen.Target)
    (fuel : Nat) : Codegen.Job := ⟨.ceremony,c,fuel,Ceremony.encode (pointInput x p)⟩

theorem disclosed_input (x : Pinned.Request) (c : Codegen.Target) (fuel : Nat) :
    (disclosed x c fuel).Denotes x ∧ (disclosed x c fuel).Proviso := ⟨rfl,trivial⟩

theorem BaseAdvertised.point (h : BaseAdvertised c x) (fuel : Nat)
    (hp : p.bytes = g2foldToEip x.sG2) :
    (publicPoint x p c fuel).Denotes x ∧ (publicPoint x p c fuel).Proviso := by
  let i := pointInput x p
  have hs : i.Represents x.sG2 := hp
  refine ⟨⟨i,x.sG2,Ceremony.decode_encode i,hs,?_⟩,i.frame,Ceremony.frame_encode,?_⟩
  · cases x; rfl
  · exact (Ceremony.Input.attested_iff hs).mpr h.setup.consistent

theorem Advertised.positive (h : Advertised t q) : DeciderRequest.Positive q.frame := by
  have hs := h.setup
  unfold Represents at hs
  cases eq : q.setup with
  | none => rw [DeciderRequest.Input.frame_test eq]; trivial
  | some a =>
    obtain ⟨xs,p⟩ := a
    rw [eq] at hs
    obtain ⟨s,hp,hg⟩ := hs
    rw [DeciderRequest.Input.frame_public eq t,DeciderRequest.Positive]
    apply (q.publicInput t xs p).attested_iff.mpr
    exact (Ceremony.Input.attested_iff (q := (q.publicInput t xs p).ceremony) (s := s) hp).mpr
      hg.consistent

theorem Advertised.attested (h : Advertised t q) :
    DeciderRequest.Attested (DeciderRequest.encode q) :=
  ⟨q.frame,by rw [DeciderRequest.frameOf,DeciderRequest.decode_encode]; rfl,h.positive⟩

/-- Installation preconditions on the full setup are obtained before
compiling any code, even on the compressed test representation. -/
theorem Advertised.model (h : Advertised t q) :
    ∃! gi, q.Denotes t gi ∧ Coherent gi ∧ gi.srs.gLagrange.length = gi.vk.domain.n := by
  suffices ex : ∃ gi, q.Denotes t gi ∧ Coherent gi ∧ gi.srs.gLagrange.length = gi.vk.domain.n by
    obtain ⟨gi,hi⟩ := ex
    exact ⟨gi,hi,fun _ k => k.1.unique hi.1⟩
  have hs := h.setup
  unfold Represents at hs
  cases eq : q.setup with
  | none =>
    exact ⟨Compact.testInput (q.seed t),by rw [DeciderRequest.Input.Denotes,eq],
      Compact.test_coherent _,Compact.test_full h.circuit.domain.size⟩
  | some a =>
    obtain ⟨xs,p⟩ := a
    rw [eq] at hs
    obtain ⟨s,hp,hg⟩ := hs
    have hd : q.Denotes t ((q.publicInput t xs p).model s) := by
      unfold DeciderRequest.Input.Denotes
      rw [eq]
      exact ⟨s,hp,rfl⟩
    exact ⟨_,hd,⟨hg.sum,rfl,hg.equation⟩,hg.full⟩


#assert_axioms Setup.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms disclosed_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.point [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.model [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
