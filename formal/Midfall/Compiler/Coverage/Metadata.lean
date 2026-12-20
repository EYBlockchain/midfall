import Midfall.Compiler.Coverage.ProtocolBuild
import Midfall.Compiler.Coverage.MetaBounds
import Midfall.Compiler.Coverage.Profile

/-! Total protocol lowering and both compiler admission gates. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}


structure Initial (v : Key) (n : Nat) (b : Nat) (cs : Array Nat) : Prop where
  key : Circuit v n
  dimensions : Dimensions v.cs v.csDegree n b
  mapped : chunks v = .ok cs
  length : cs.size = v.cs.lookups.size
  bound : ∀ c ∈ cs.toList, c ≤ 33

theorem Circuit.initial (h : Circuit vk n) : ∃ b cs, Initial vk n b cs := by
  obtain ⟨b,hd⟩ := h.bounded
  obtain ⟨cs,hc,hl,hw⟩ := h.chunks
  exact ⟨b,cs,h,hd,hc,hl,hw⟩

variable {b : Nat} {cs : Array Nat}

theorem Initial.fits (h : Initial vk n b cs) : (schedule vk b cs).Fits :=
  h.key.fits h.length h.bound

theorem Initial.protocol (h : Initial vk n b cs) :
    ProtocolPlan.fromConstraintSystem Features.solidity vk.cs 1 =
      .ok (schedule vk b cs).plan :=
  h.key.protocol_of_valid h.mapped ((blindCount_iff _ _).mp h.dimensions.blind.1)
    ((schedule vk b cs).validated h.fits)

theorem Initial.meta (h : Initial vk n b cs) :
    ConstraintSystemMeta.new Features.solidity vk.cs 1 = .ok (schedule vk b cs).metadata := by
  rw [ConstraintSystemMeta.new,h.protocol]
  rfl

theorem Initial.bounded (h : Initial vk n b cs) :
    MetaCountsBound (schedule vk b cs).metadata :=
  h.key.counts h.dimensions h.length h.bound

theorem Initial.validated (h : Initial vk n b cs) :
    (schedule vk b cs).metadata.validateAgainstProtocol = .ok () :=
  Streams.checks _ h.fits

theorem Circuit.metadata (h : Circuit vk n) :
    ∃ m, ConstraintSystemMeta.new Features.solidity vk.cs 1 = .ok m ∧
      MetaCountsBound m ∧ m.validateAgainstProtocol = .ok () := by
  obtain ⟨b,cs,h⟩ := h.initial
  exact ⟨_,h.meta,h.bounded,h.validated⟩

theorem Circuit.raw (h : Circuit gi.vk n) (hc : gi.cfg.numCommittedInstances = 1) :
    ∃ m, rawMetaOf gi = some m ∧ metaCountsBoundB m = true := by
  obtain ⟨m,he,hc',_⟩ := h.metadata
  refine ⟨m,?_,counts_bool hc'⟩
  unfold rawMetaOf
  erw [hc,he]

theorem BaseAdvertised.admissible (h : BaseAdvertised c x) : Release.admissible x.input = true := by
  have hkey : Circuit x.input.vk x.instances := h.circuit
  obtain ⟨m,he,hb⟩ := hkey.raw (gi := x.input) rfl
  simp only [Release.admissible,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨h.profile,h.setup.full⟩,?_⟩
  erw [he]
  exact hb

theorem Advertised.admitted (h : Advertised t q) (hd : q.Denotes t gi) :
    Decider.admitInput gi t = true := by
  obtain ⟨gi',⟨hd',_,hl⟩,_⟩ := h.model
  have hi := hd'.unique hd
  subst gi'
  have hk : Circuit gi.vk q.instances := hd.fields.1.symm ▸ h.circuit
  have hc : gi.cfg.numCommittedInstances = 1 := by rw [hd.fields.2.1]; rfl
  obtain ⟨m,he,hb⟩ := hk.raw hc
  simp only [Decider.admitInput,he,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨h.accepted hd,hl⟩,hb⟩


#assert_axioms Circuit.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.fits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.protocol [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.meta [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.validated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.metadata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms BaseAdvertised.admissible [propext, Classical.choice, Quot.sound] native []
#assert_axioms Advertised.admitted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
