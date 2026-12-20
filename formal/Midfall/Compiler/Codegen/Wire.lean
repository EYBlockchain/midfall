import Midfall.Compiler.Codegen.Build

/-! Every encoded call selects the verifier, including calls carrying an invalid proof. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Codegen

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Solidity (Mode Bundle Released Context Yes No Exact fresh Native)
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {fuel : Nat} {b : Bundle}


open Scope.Lookup (Run Deployment Initialized)
open Release (Artifact BackendLaws Files)
variable {a x y : Artifact} {files : Files} {product : PairingProduct} {gas : ExternalGas}
  {C : Context} {W : ExecEnv} {addr : U256} {cd π : Bytes} {u : Array (Fr r)} {o : Obs}


variable {target other : Target} {budget : Nat} {X Y : Context} {args : Bytes} {bid : U256}

open Midfall.LoweringV3

theorem certified (h : generate fuel gi target = some a) :
    Solidity.Certified gi target.mode a.bundle.base := by
  obtain ⟨ref,he,hb⟩ := canonical h
  rw [←hb]
  exact (Release.released he).1.source

theorem decoded (h : generate fuel gi target = some a)
    (codec : G1CodecLaws gi.E.g1) (he : a.encode gi π u = .ok cd) :
    ∃ ms, decodeWire (p := r) (RepackedProofLayoutPlan.fromProofLayout a.out.out.plan.proofLayout)
      gi.E.g1 π = some ms ∧
      decodeCalldata (p := r) a.out.out.plan.proofLayout gi.cfg.numInstances gi.E.g1 cd =
        some (ms,(u.toList.map frWord).toArray) := by
  let R := a.render gi
  have hf : WireFacts R := (certified h).common.wire
  have hn : u.size = R.cfg.numInstances := Solidity.arity he
  obtain ⟨ms,hw,hcd⟩ := (encoded_iff_wire R hn).mp he
  refine ⟨ms,hw,?_⟩
  rw [hcd]
  apply calldata_roundtrip (p := r) (le_of_lt hf.fieldBound) R.plan.proofLayout hf.start
    hf.width hf.finish R.E.g1 codec ms (decodeWire_slots _ _ _ hw) R.cfg.numInstances
    (u.toList.map frWord) (by simp [hn]) _ hf.total
  intro w hm
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm
  exact frWord_toNat_lt hf.fieldBound x

/-- All successful encodings, even for false proofs, are in the
method's domain. They cannot land on a getter or the unknown selector. -/
theorem method (h : generate fuel gi target = some a) (codec : G1CodecLaws gi.E.g1)
    (he : a.encode gi π u = .ok cd) : Runtime.Method cd := by
  obtain ⟨_,_,hd⟩ := decoded h codec he
  refine ⟨(decodeCalldata_facts _ _ _ _ _ _ hd).1,?_⟩
  rw [cdSize_of_decodes (p := r) _ _ _ _ _ _ hd]
  exact (certified h).common.size

theorem common (hx : generate fuel gi target = some x) (hy : generate budget gi other = some y) :
    x.out.out.plan.proofLayout = y.out.out.plan.proofLayout ∧ x.out.fingerprint = y.out.fingerprint ∧
    (∀ π u, x.encode gi π u = y.encode gi π u) ∧
    (∀ cd, LeanAccepts (x.render gi) keccak256 cd ↔ LeanAccepts (y.render gi) keccak256 cd) := by
  have xgood := certified hx
  have ygood := certified hy
  have hi := xgood.interface ygood
  exact ⟨hi.layout,(Release.base_run xgood.evidence).same_fingerprint
    (Release.base_run ygood.evidence),same_calls _ hi⟩


#assert_axioms certified [propext, Classical.choice, Quot.sound] native []
#assert_axioms decoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms method [propext, Classical.choice, Quot.sound] native []
#assert_axioms common [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Codegen
