import Midfall.Compiler.Decider.Runtime
import Midfall.Compiler.Canonical
import Midfall.Compiler.Agreement

/-! Derive the shared ABI independently of the backend or placement. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle viewOf At Exact top front mainBlock fresh Yes No invalid returns)
open YulSemantics (FunEnv VEnv ExecStmts Outcome)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Source (Body Verifier)
variable [DecidableEq G₂] {b : Bundle} {fuel : Nat} {target : Target} {z : Variant}
  {files : Files} {job : Build} {v : Verifier} {addr : U256} {qe : Option U256}
  {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t : EvmState} {W : ExecEnv} {o : Obs} {p : Shell.Pin}
open Release (BackendLaws)
variable {C : Context} {pin : Evaluator.Pin} {q : U256} {src : Bytes}
open Solidity (Bounds buildSelector authorizedSelector)
open Direct (word)
open Midfall.Lowering.Stage (Decoded)
variable {gi' : GenInput r G₁ G₂ Gₜ} {job' : Build} {target' : Target}
  {budget : Nat} {v' : Verifier} {C' : Context} {product' : PairingProduct} {gas' : ExternalGas}

open Solidity (callLayout FromRaw)
variable {a : Solidity.Artifact}

theorem lowered_layout (h : Lowered gi a) :
    ∃ raw, ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances =
      .ok raw ∧ FromRaw raw a.output.out.plan.proofLayout := by
  cases h with
  | direct h _ _ => exact Solidity.direct_raw h
  | @qvm o hg =>
    cases hg with
    | relative h =>
      obtain ⟨raw,_,_,hr,_,_,_,p⟩ := h.lowering
      exact ⟨raw,hr,Solidity.from_meta p.meta_eq p.wire⟩
    | original hg =>
      obtain ⟨raw,p,hr,hp,rfl⟩ := pfx_plan_of_generated (generated_of hg)
      obtain ⟨m,L,hm,hl,he⟩ := LoweringV3.newFromVk_meta_layout _ _ _ _ _ _ _ _ hp
      have h' := LoweringV3.newFromVk_meta_numEvals _ _ _ _ _ _ _ hp
      rw [hm] at h'
      refine ⟨raw,hr,?_⟩
      change FromRaw raw (renderOf gi o).plan.proofLayout
      rw [hl]
      exact Solidity.from_meta h' he

theorem Built.layout (h : Built fuel gi target job v) :
    callLayout gi = some job.out.out.plan.proofLayout := by
  obtain ⟨raw,hr,hl⟩ := lowered_layout h.engine.lowered
  have hn := ((NativeSchedule.check_iff _ _).mp h.engine.schedule).points
  change NativeSchedule.pointSetCount? gi.vk = some job.out.out.plan.proofLayout.qEvals.itemCount at hn
  unfold FromRaw at hl
  simp only [callLayout,hr,Except.toOption,Option.bind_eq_bind,Option.bind_some,hn,hl]

/-- Quotient flags may differ, as may the placement, optimizer settings,
setup fingerprint representation, build identifier and VK runtime layout. -/
structure SameInput (x y : GenInput r G₁ G₂ Gₜ) : Prop where
  env : x.E = y.E
  key : x.vk = y.vk
  config : x.cfg = y.cfg
  params : parameters x = parameters y

omit [DecidableEq G₂] in
theorem SameInput.refl (gi : GenInput r G₁ G₂ Gₜ) : SameInput gi gi := ⟨rfl,rfl,rfl,rfl⟩

omit [DecidableEq G₂] in
theorem SameInput.native (h : SameInput gi gi') :
    Native gi π u ↔ Native gi' π u := by
  unfold Native verify prepareProof finalCheck
  rw [h.env,h.key,h.config,h.params]

omit [DecidableEq G₂] in
theorem SameInput.layout (h : SameInput gi gi') : callLayout gi = callLayout gi' := by
  unfold callLayout
  rw [h.key,h.config]

theorem common (h : Built fuel gi target job v) (k : Built budget gi' target' job' v')
    (eq : SameInput gi gi') :
    job.out.out.plan.proofLayout = job'.out.out.plan.proofLayout ∧
    (∀ π u, job.encode gi π u = job'.encode gi' π u) ∧
    (∀ cd, Raw gi job.out cd ↔ Raw gi' job'.out cd) := by
  have l := Option.some.inj (h.layout.symm.trans (eq.layout.trans k.layout))
  have same : SameInterface (job.render gi) (job'.render gi') :=
    ⟨eq.env,eq.params,eq.key,congrArg (·.numInstances) eq.config,l⟩
  refine ⟨l,(same_calls _ same).1,?_⟩
  intro cd
  have cfg : (job.render gi).cfg = (job'.render gi').cfg := eq.config
  change LeanAcceptsAcc (job.render gi) keccak256 cd ↔ LeanAcceptsAcc (job'.render gi') keccak256 cd
  unfold LeanAcceptsAcc accFinalCheck vkDigestWordOf
  rw [same.env,same.params,same.key,cfg,same.layout]

theorem Built.method_of_encoding (h : Built fuel gi target job v)
    (hc : G1CodecLaws gi.E.g1) (he : job.encode gi π u = .ok cd) : Runtime.Method cd := by
  obtain ⟨ms,_,hd,_⟩ := decode_of_encoding _ h.engine.wire hc (Solidity.arity he) he
  refine ⟨(decodeCalldata_facts _ _ _ _ _ _ hd).1, ?_⟩
  rw [LoweringV3.cdSize_of_decodes (p := r) _ _ _ _ _ _ hd]
  exact h.engine.size

#assert_axioms lowered_layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms SameInput.native [propext, Classical.choice, Quot.sound] native []
#assert_axioms common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.method_of_encoding [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
