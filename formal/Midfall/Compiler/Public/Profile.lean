import Midfall.Compiler.Public.Setup

/-! What successful compilation implies about the input, run and output. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Release

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Solidity (Mode Bundle Released Context Run Yes No Exact SourceYes fresh Native)
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {fuel : Nat} {b : Bundle}


variable {a x y : Artifact} {files : Files}

/-- All fields mention the request alone. A native proof, proof-dependent
challenge restrictions and a generated plan are absent. -/
structure InputOK (gi : GenInput r G₁ G₂ Gₜ) : Prop extends Shape gi, Coherent gi where
  basis : gi.srs.gLagrange.length = gi.vk.domain.n
  dimensions : ∃ raw, rawMetaOf gi = some raw ∧ MetaCountsBound raw
  publicCount : gi.cfg.numInstances < 2^31
  truncWidth : Halo2.divCeil (Halo2.divCeil gi.E.field.numBits 8) 2 = 16
  domainN : gi.vk.domain.n = 2^gi.vk.domain.k
  baryWeight : gi.vk.domain.barycentricWeight = ((2^gi.vk.domain.k : ℕ) : Fr r)⁻¹
  inverse : gi.vk.domain.omegaInv * gi.vk.domain.omega = 1
  order : orderExactly gi.vk.domain.omega gi.vk.domain.n
  features : gi.features = "truncated-challenges"
  literal : gi.frDelta = hashHex gi.E.delta.val
  delta : gi.E.delta.val = Inline.natOfLiteral gi.frDelta

theorem input (h : compile fuel gi m = some a) : InputOK gi := by
  have had := (compile_iff.mp h).1
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at had
  obtain ⟨⟨⟨hs,hm⟩,n⟩,hr⟩ := had
  simp only [metadataCheck,Bool.and_eq_true,decide_eq_true_eq] at hm
  have h₁ := (released h).1
  have e := h₁.source.common.env
  refine ⟨(profileCheck_iff _).mp hs, coherent h, n,?_,h₁.suitable.2.2.1,e.truncWidth,
    e.domainN.1,e.baryWeight,e.omegaInvMul,e.omegaOrder,hm.1.1,hm.1.2,hm.2⟩
  split at hr
  · rename_i raw he
    exact ⟨raw,he,metaCountsBound_of_b hr⟩
  · contradiction

/-- The derivation from the two original generation functions to the
specific bytes includes the intermediate materializations and all repairs. -/
structure Provenance (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (a : Artifact) : Prop where
  mode : a.bundle.base.mode = m
  base : Base gi a.out
  vm : m = .qvm → Arithmetic.Produced gi a.out
  direct : m = .direct → ∃ p fs, a.bundle.base = .direct p fs ∧ Direct.Generated gi p
  planned : Solidity.compile fuel gi m (relocated fuel gi m) = some a.bundle.base
  guarded : Solidity.protect gi a.bundle.base = some a.bundle
  stamped : Solidity.stamp fuel gi m (relocated fuel gi m) = some a.bundle
  checked : Solidity.release fuel gi m (relocated fuel gi m) = some a.bundle
  files : a.files = a.bundle.stamped gi

theorem in_vm {art : Solidity.Artifact} (hc : Solidity.Certified gi m art) (hm : m = .qvm) :
    Arithmetic.Post gi art.output := by
  have eq := hc.mode.trans hm
  cases hc.evidence with
  | qvm hv _ => exact hv
  | direct => contradiction

theorem in_direct {art : Solidity.Artifact} (hc : Solidity.Certified gi m art)
    (hm : m = .direct) : ∃ p fs, art = .direct p fs ∧
    Direct.Certificate gi p ∧ Direct.parse p.build = some fs := by
  have eq := hc.mode.trans hm
  cases hc.evidence with
  | qvm => contradiction
  | direct hd hp => exact ⟨_,_,rfl,hd,hp⟩

theorem provenance (h : compile fuel gi m = some a) : Provenance fuel gi m a := by
  obtain ⟨_,b,hb,_,rfl⟩ := compile_iff.mp h
  have certified := (Solidity.release_sound hb).source
  have hs := (Option.filter_eq_some_iff.mp hb).1
  have hg := (Option.filter_eq_some_iff.mp hs).1
  obtain ⟨a,ha,hp⟩ := Option.bind_eq_some_iff.mp hg
  obtain rfl := (Solidity.protect_ok (Solidity.compile_ok ha) hp).1
  refine ⟨certified.mode,base_run certified.evidence,?_,?_,ha,hp,hs,hb,rfl⟩
  · exact fun hm => (in_vm certified hm).generated
  · intro hm
    obtain ⟨p,fs,eq,hd,_⟩ := in_direct certified hm
    exact ⟨p,fs,eq,hd.generated⟩

/-- Each lowering carries its own validation evidence. -/
structure ValidFor (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (a : Artifact) : Prop where
  common : Shared gi a.out
  verified : Released fuel gi m a.bundle
  vm : m = .qvm → Arithmetic.Post gi a.out
  direct : m = .direct → ∃ p fs, a.bundle.base = .direct p fs ∧
    Direct.Certificate gi p ∧ Direct.parse p.build = some fs
  size : a.out.out.plan.vk.len < 2^200
  wire : Solidity.callLayout gi = some a.out.out.plan.proofLayout

theorem valid (h : compile fuel gi m = some a) : ValidFor fuel gi m a := by
  have hc := (released h).1
  refine ⟨hc.source.common,hc,?_,?_,?_,layout h⟩
  · exact in_vm hc.source
  · exact in_direct hc.source
  · obtain ⟨_,b,_,hs,rfl⟩ := compile_iff.mp h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hs).1

theorem same_fingerprint {budget : Nat}
    (hx : compile fuel gi .qvm = some x) (hy : compile budget gi .direct = some y) :
    x.out.fingerprint = y.out.fingerprint :=
  (provenance hx).base.same_fingerprint (provenance hy).base


#assert_axioms input [propext, Classical.choice, Quot.sound] native []
#assert_axioms in_vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms in_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms provenance [propext, Classical.choice, Quot.sound] native []
#assert_axioms valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_fingerprint [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Release
