import Midfall.Compiler.Backend.ExampleProfile
import Midfall.Compiler.Backend.ExampleNative

/-!
Concrete agreement of the two raw generators on the proof stream and
their caller-facing calldata, independently of release validation.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance wireModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance wireModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example

def wireCheckFor (o : CertOut) : Bool :=
  wireCheck (renderOf input o) &&
  decide (callLayout input = some o.out.plan.proofLayout) &&
  NativeSchedule.check input.vk o.out.plan.proofLayout &&
  decide (callSize (renderOf input o) = 964)

def bothLayouts : Bool :=
  match Midfall.Generator.Certified.generate input, Direct.generate input with
  | .ok q, .ok d => wireCheckFor q && wireCheckFor d.result
  | _,_ => false

def packet (π : G₁z) : Option Bytes := do
  let l ← callLayout input
  (Midfall.Lowering.repackThenEncode (p := r) input.cfg.numInstances
    (RepackedProofLayoutPlan.fromProofLayout l) env.g1 (proof π) #[0]).toOption

set_option maxRecDepth 8192 in
theorem layouts : bothLayouts = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem packet_size : (packet g1zGen).map ByteArray.size = some 964 := by decide +kernel

variable {o : CertOut} {q : CertOut} {d : Direct.Product} {cd : Bytes}

theorem works (hq : Generates input q) (hd : Direct.generate input = .ok d) :
    wireCheckFor q = true ∧ wireCheckFor d.result = true := by
  have h := layouts
  unfold Generates at hq
  simp only [bothLayouts, hq, hd, Bool.and_eq_true] at h
  exact h

theorem emit (h : wireCheckFor o = true) (π : G₁z) :
    packet π = (LoweringV3.calldataOfV3 (renderOf input o) (proof π) #[0]).toOption := by
  simp only [wireCheckFor, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [packet, h.1.1.2, env_eq, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem encoded (h : wireCheckFor o = true) (hb : packet g1zGen = some cd) :
    LoweringV3.calldataOfV3 (renderOf input o) (proof g1zGen) #[0] = .ok cd := by
  rw [emit h] at hb
  cases eq : LoweringV3.calldataOfV3 (renderOf input o) (proof g1zGen) #[0] with
  | ok bs => rw [eq] at hb; cases hb; rfl
  | error e => rw [eq] at hb; cases hb

structure Sample (o : CertOut) (good bad : Bytes) : Prop where
  transport : Transport (renderOf input o)
  goodWire : LoweringV3.calldataOfV3 (renderOf input o) (proof 1) #[0] = .ok good
  badWire : LoweringV3.calldataOfV3 (renderOf input o) (proof g1zGen) #[0] = .ok bad
  yes : LeanAccepts (renderOf input o) keccak256 good
  no : ¬ LeanAccepts (renderOf input o) keccak256 bad

theorem wire_transport (h : wireCheckFor o = true) : Transport (renderOf input o) := by
  simp only [wireCheckFor, Bool.and_eq_true] at h
  exact NativeSchedule.transport _ h.1.2 profile.wf ((wireCheck_iff _).mp h.1.1.1)
    codec.toG1CodecLaws

theorem wire_samples (h : wireCheckFor o = true) :
    ∃ good bad : Bytes, good.size = 964 ∧ bad.size = 964 ∧ good ≠ bad ∧ Sample o good bad := by
  obtain ⟨bad,hb,size⟩ := Option.map_eq_some_iff.mp packet_size
  have tr := wire_transport h
  obtain ⟨good,hg,yes⟩ := (tr (proof 1) #[0] rfl).mp accepted
  have he := encoded h hb
  simp only [wireCheckFor, Bool.and_eq_true, decide_eq_true_eq] at h
  have sz : good.size = 964 := by
    obtain ⟨_,_,_,hd,_⟩ := yes
    exact (LoweringV3.cdSize_of_decodes (p := r) _ _ _ _ _ _ hd).trans h.2
  have no : ¬ LeanAccepts (renderOf input o) keccak256 bad := by
    intro ok
    exact changed_opening ((tr (proof g1zGen) #[0] rfl).mpr ⟨_,he,ok⟩)
  exact ⟨good,bad,sz,size,fun eq => no (eq ▸ yes),⟨tr,hg,he,yes,no⟩⟩

theorem raw_witness :
    ∃ q d, ∃ good bad : Bytes, Generates input q ∧ Direct.generate input = .ok d ∧
      good.size = 964 ∧ bad.size = 964 ∧ good ≠ bad ∧ Sample q good bad ∧
      Sample d.result good bad := by
  obtain ⟨⟨q,hq⟩,⟨d,hd⟩⟩ := generated
  obtain ⟨qh,dh⟩ := works hq hd
  obtain ⟨good,bad,hg,hb,hne,s⟩ := wire_samples qh
  refine ⟨q,d,good,bad,hq,hd,hg,hb,hne,s,?_⟩
  have layout (o : CertOut) (h : wireCheckFor o = true) :
      callLayout input = some o.out.plan.proofLayout := by
    simp only [wireCheckFor, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.2
  have common : SameInterface (renderOf input q) (renderOf input d.result) :=
    ⟨rfl,rfl,rfl,rfl,Option.some.inj ((layout _ qh).symm.trans (layout _ dh))⟩
  obtain ⟨eq,iff⟩ := same_calls _ common
  exact ⟨wire_transport dh, (eq _ _).symm.trans s.goodWire, (eq _ _).symm.trans s.badWire,
    (iff _).mp s.yes, mt (iff _).mpr s.no⟩

#assert_axioms layouts [propext, Classical.choice, Quot.sound] native []
#assert_axioms packet_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms wire_transport [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_witness [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
