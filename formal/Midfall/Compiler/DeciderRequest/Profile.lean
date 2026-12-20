import Midfall.Compiler.DeciderRequest.Model
import Midfall.Compiler.Decider.Wire

/-! The exact request fields and early bounds implied by every accepted decider build. -/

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

variable {gi gj : Model} {u : Target}

namespace Input

/-- These checks happen before constructing a test basis. All of them are
already implied by the checked compiler, including the exact arity of the
accumulator and the nonzero evaluator pin on split placements. -/
def preflight (q : Input) (t : Target) : Bool :=
  decide (q.key.domain.k < 64) && decide (q.instances < 2^31) &&
    (match q.accOffset with
     | none => true
     | some i => decide (i + 12 = q.instances)) && Decider.placement (q.flags t)

theorem Denotes.metadata (h : q.Denotes t gi) :
    gi.cfg.numInstances = q.instances ∧ gi.cfg.numCommittedInstances = 1 ∧
    gi.cfg.accumulator = q.accOffset.map (fun i => Generator.AccumulatorEncoding.new i 7 56) ∧
    gi.flags.provenance = q.tag ∧ t.matches gi.flags := by
  rw [h.fields.2.1,h.fields.2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Denotes.same (h : q.Denotes t gi) (k : q.Denotes u gj) :
    Decider.SameInput gi gj := by
  unfold Denotes at h k
  cases hs : q.setup with
  | none =>
    rw [hs] at h k
    subst gi
    subst gj
    exact ⟨rfl,rfl,rfl,rfl⟩
  | some a =>
    rcases a with ⟨xs,p⟩
    rw [hs] at h k
    obtain ⟨s,hs,rfl⟩ := h
    obtain ⟨v,hv,rfl⟩ := k
    rw [Ceremony.Input.unique hs hv]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem Denotes.offset (h : q.Denotes t gi) (ha : Decider.Accepted gi)
    {i : Nat} (hi : q.accOffset = some i) : i + 12 = q.instances := by
  have he := h.metadata.2.2.1
  rw [hi,Option.map_some] at he
  rcases ha.form with hn | hp
  · cases hn.symm.trans he
  · obtain ⟨j,hj,hlen,_⟩ := hp.acc
    have eq := congrArg Generator.AccumulatorEncoding.offset (Option.some.inj (he.symm.trans hj))
    change i = j at eq
    exact (congrArg (· + 12) eq).trans (hlen.trans h.metadata.1)

theorem preflight_ok (h : q.Denotes t gi) {v : Source.Verifier}
    (hb : Decider.Built fuel gi t job v) : q.preflight t = true := by
  have hk : gi.vk.domain.k < 64 := hb.engine.input.shape.k
  have hn : gi.cfg.numInstances < 2^31 := hb.engine.suitable.2.2.1
  have hp := Decider.placement_iff.mpr hb.engine.input.placed
  rw [h.fields.1] at hk
  rw [h.metadata.1] at hn
  rw [h.fields.2.2] at hp
  simp only [preflight,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨hk,hn⟩,?_⟩,hp⟩
  cases hi : q.accOffset with
  | none => rfl
  | some i => exact decide_eq_true (h.offset hb.engine.input.toAccepted hi)

theorem inadmissible (h : q.Denotes t gi) (bad : q.preflight t ≠ true) :
    Decider.generate fuel gi t = none := by
  cases hg : Decider.generate fuel gi t with
  | none => rfl
  | some job =>
    obtain ⟨_,hb⟩ := Decider.built hg
    exact (bad (preflight_ok h hb)).elim

end Input

theorem Denotes.same (h : Denotes bs t gi) (k : Denotes bs u gj) :
    Decider.SameInput gi gj := by
  obtain ⟨x,hx,hi⟩ := h
  obtain ⟨y,hy,hj⟩ := k
  cases injective (hx.trans hy.symm)
  exact hi.same hj

#assert_axioms Input.Denotes.metadata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.Denotes.same [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.Denotes.offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.preflight_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.inadmissible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Denotes.same [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.DeciderRequest

