import Midfall.Compiler.Coverage.Setup
import Midfall.Compiler.Accumulator.Native

/-! Deriving feature checks, payload geometry and target admission. -/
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


theorem Circuit.bound (h : Circuit vk n) : vk.domain.k < 64 ∧ n < 2^64 :=
  ⟨Nat.lt_of_le_of_lt h.domain.k (by decide),lt_trans h.instances (by decide)⟩

theorem Circuit.shape (h : Circuit x.key x.instances) : Shape x.input :=
  ⟨h.bound.1,h.bound.2,by decide,h.queries.advice,⟨h.queries.two,rfl⟩,⟨rfl,rfl⟩,
    rfl,⟨rfl,rfl⟩,rfl,h.domain.wf,fun p _ => Backend.holds.g1Valid p⟩

theorem literal : Pinned.delta.val = Inline.natOfLiteral (hashHex Pinned.delta.val) := by
  decide +kernel

theorem BaseAdvertised.profile (h : BaseAdvertised c x) :
    profileCheck x.input = true ∧ metadataCheck x.input = true :=
  ⟨(profileCheck_iff _).mpr h.circuit.shape,by
    simp only [metadataCheck,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨rfl,rfl⟩,literal⟩⟩

theorem Legal.placement (h : Legal t) (q : Input) :
    Decider.placement (q.flags t) = true := by
  cases t with
  | external p =>
    rcases p with ⟨n,k⟩
    exact decide_eq_true h
  | qvm | direct | optimized => rfl

theorem Advertised.preflight (h : Advertised t q) : q.preflight t = true := by
  simp only [DeciderRequest.Input.preflight,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨h.circuit.bound.1,h.circuit.instances⟩,?_⟩,h.legal.placement q⟩
  have hs := h.carried
  unfold Suffix at hs
  cases eq : q.accOffset with
  | none => rfl
  | some i => rw [eq] at hs; exact decide_eq_true hs

theorem carried_count (i : Nat) :
    (Accumulator.encoding i).fixedScalarCount (i + 12) = some 0 := by
  have hi : (Array.replicate (i+12) (0 : Word256)).size = i + 12 := by simp
  simpa only [hi] using Accumulator.fixed (offset := i) hi

theorem Suffix.supported (h : Suffix q) :
    (q.cfg.accumulator.isNone || Decider.encoding q.cfg.accumulator q.instances) = true := by
  unfold Suffix at h
  unfold DeciderRequest.Input.cfg
  cases eq : q.accOffset with
  | none => rfl
  | some i =>
    rw [eq] at h
    apply Bool.or_eq_true_iff.mpr
    right
    exact decide_eq_true ⟨rfl,rfl,h,by rw [←h]; exact carried_count i⟩

theorem Advertised.accepted (h : Advertised t q) (hd : q.Denotes t gi) :
    Decider.accepted gi = true ∧ t.matches gi.flags := by
  refine ⟨?_,hd.metadata.2.2.2.2⟩
  have d := h.circuit
  have cfg : gi.cfg = q.cfg := hd.fields.2.1
  have hf := hd.fields.2.2
  have hv := hd.fields.1
  have hc : gi.E.g1 = g1CodecC ∧ Decider.metadata gi = true := by
    unfold DeciderRequest.Input.Denotes at hd
    split at hd
    · subst gi
      exact ⟨rfl,Decider.metadata_iff.mpr ⟨.inl rfl,rfl,rfl,literal⟩⟩
    · obtain ⟨s,_,rfl⟩ := hd
      exact ⟨rfl,Decider.metadata_iff.mpr ⟨.inl rfl,rfl,rfl,literal⟩⟩
  have shape : Shape (Decider.core gi) := by
    unfold Decider.core
    rw [cfg,hf,hv]
    exact ⟨d.bound.1,d.bound.2,by decide,d.queries.advice,⟨d.queries.two,rfl⟩,
      ⟨rfl,rfl⟩,rfl,⟨rfl,rfl⟩,rfl,d.domain.wf,fun a _ => by
        change LoweringV2.ptReadable (gi.E.g1.toEip a)
        rw [hc.1]
        exact Backend.holds.g1Valid a⟩
  simp only [Decider.accepted,Bool.and_eq_true]
  exact ⟨⟨⟨(profileCheck_iff _).mpr shape,hc.2⟩,hf.symm ▸ h.legal.placement q⟩,by rw [cfg]; exact h.carried.supported⟩


#assert_axioms literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.profile [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legal.placement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.preflight [propext, Classical.choice, Quot.sound] native []
#assert_axioms carried_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Suffix.supported [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.accepted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
