import Midfall.Compiler.Solidity

/-! The call layout is uniquely determined by the input, even for independent builds. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}


/-- Call layout computed from the request. No quotient planner, key size,
memory location or generated text is used. -/
def callLayout (gi : GenInput r G₁ G₂ Gₜ) : Option ProofCalldataLayout := do
  let raw ← (ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances).toOption
  let n ← NativeSchedule.pointSetCount? gi.vk
  (ProofCalldataLayout.fromProtocol raw.protocol abiVerifyProofProofCptr raw.numEvals n).toOption

def FromRaw (raw : ConstraintSystemMeta) (L : ProofCalldataLayout) : Prop :=
  ProofCalldataLayout.fromProtocol raw.protocol abiVerifyProofProofCptr
    raw.numEvals L.qEvals.itemCount = .ok L

theorem from_meta {raw m : ConstraintSystemMeta} {L : ProofCalldataLayout}
    (hm : m.numEvals = raw.numEvals ∧ m.protocol = raw.protocol)
    (hl : ProofCalldataLayout.fromProtocol m.protocol abiVerifyProofProofCptr
      m.numEvals m.numPointSets = .ok L) : FromRaw raw L := by
  unfold FromRaw
  rw [← hm.1, ← hm.2, LoweringV3.fromProtocol_qEvals_itemCount _ _ _ _ hl]
  exact hl

theorem vm_raw {o : CertOut} (h : VmPost gi o) :
    ∃ raw, ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances =
      .ok raw ∧ FromRaw raw o.out.plan.proofLayout := by
  obtain ⟨raw,p,hr,hp,rfl⟩ := pfx_plan_of_generated h.valid.generated
  obtain ⟨m,L,hm,hl,he⟩ := LoweringV3.newFromVk_meta_layout _ _ _ _ _ _ _ _ hp
  have h' := LoweringV3.newFromVk_meta_numEvals _ _ _ _ _ _ _ hp
  rw [hm] at h'
  refine ⟨raw,hr,?_⟩
  change FromRaw raw (renderOf gi o).plan.proofLayout
  rw [hl]
  exact from_meta h' he

theorem direct_plan_raw {typed : Bool} {delta : FrR} {cs : ConstraintSystem FrR} {cfg : GeneratorConfig}
    {raw : ConstraintSystemMeta} {vk : Halo2VerifyingKey} {gs : Direct.Gates}
    {l : Vm.Plan} {builder : Direct.Build}
    (ok : Direct.plan delta cs cfg raw vk gs typed = .ok (l, builder)) :
    FromRaw raw l.proofLayout := by
  unfold Direct.plan at ok
  obtain ⟨⟨vp, m, d, pre⟩, hm, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  obtain ⟨proof, he, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  have h := LoweringV3.metaDataForStableStaticLayout_meta_preserved _ rfl _ _ _ _ hm
  have hl := from_meta h he
  obtain ⟨scratch, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  obtain ⟨pcs, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  obtain ⟨acc, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  obtain ⟨mem, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  cases ho : vk.quotientConstOffsetWords with
  | none => simp only [ho] at ok; contradiction
  | some off =>
    simp only [ho] at ok
    obtain ⟨fs, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
    obtain ⟨parts, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
    obtain ⟨recd, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
    split at ok
    · cases ok
      exact hl
    · contradiction
    · contradiction

theorem direct_raw {o : Direct.Product} (h : Direct.Generated gi o) :
    ∃ raw, ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances =
      .ok raw ∧ FromRaw raw o.result.out.plan.proofLayout := by
  obtain ⟨typed,ok⟩ := h.built
  unfold Direct.generate at ok
  split at ok
  · contradiction
  · cases hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList with
    | none => simp only [hg] at ok; contradiction
    | some gs =>
      simp only [hg] at ok
      obtain ⟨raw, hr, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
      obtain ⟨vk, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
      obtain ⟨fp, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
      obtain ⟨⟨pl, b⟩, hplan, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
      obtain ⟨model, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
      split at ok
      · cases ok
        exact ⟨raw,hr,direct_plan_raw hplan⟩
      · cases ok

theorem Evidence.raw (h : Evidence gi art) :
    ∃ raw, ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances =
      .ok raw ∧ FromRaw raw art.output.out.plan.proofLayout := by
  cases h with
  | qvm h _ =>
    rcases h.validation with ht | ⟨ht,_⟩
    · exact vm_raw ht
    · obtain ⟨raw,_,_,hr,_,_,_,p⟩ := ht.lowering
      exact ⟨raw,hr,from_meta p.meta_eq p.wire⟩
  | direct h _ => exact direct_raw h.generated

theorem Certified.layout (h : Certified gi m art) :
    callLayout gi = some art.output.out.plan.proofLayout := by
  obtain ⟨raw,hr,hl⟩ := h.evidence.raw
  have hn := ((NativeSchedule.check_iff _ _).mp h.schedule).points
  change NativeSchedule.pointSetCount? gi.vk = some art.output.out.plan.proofLayout.qEvals.itemCount at hn
  unfold FromRaw at hl
  simp only [callLayout,hr,Except.toOption,Option.bind_eq_bind,Option.bind_some,hn,hl]

theorem Certified.interface {a : Artifact} {m' : Mode} (h : Certified gi m art)
    (h' : Certified gi m' a) : SameInterface (renderOf gi art.output) (renderOf gi a.output) :=
  ⟨rfl,rfl,rfl,rfl,Option.some.inj (h.layout.symm.trans h'.layout)⟩


#assert_axioms vm_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_plan_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certified.interface [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
