import Midfall.Compiler.Decider.Provenance
import Midfall.Compiler.Decider.Plain

/-! Certified source compilation for plain and carried openings, inline or externally evaluated. -/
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
open Scope.Lookup (KeyBody KeyInit KeyRun)
open Solidity.Interface (keyOutput)
open Constructor (attached)
variable {args : Bytes} {code : List UInt8} {res : Deploy.Result}
  {exit : Outcome} {world : ExecEnv}
variable {site : Site}

/-- All constructor inputs, source blocks and deployed entry points.
`product` models the pairing operation. External evaluator calls execute
the supplied third file, never a caller-provided success relation. -/
structure SourceAPI (gi : GenInput r G₁ G₂ Gₜ) (target : Target) (job : Build)
    (v : Verifier) (product : PairingProduct) (gas : ExternalGas) : Prop where
  key : ∀ c W o, Network product c gas →
    (KeyInit c gas job.files.key W o ↔ o = keyOutput job.out W)
  ctor : ∀ c W args res, Network product c gas →
    (Construct c gas job.files.verifier W args res ↔
      res = Deploy.predict target.pin v W args)
  deploy : ∀ W addr site, W.callvalue = 0 → addr.toNat < 2^160 →
    Site.Ready site addr → target.pin = Site.pin site →
    Initialized product gas job.files (Site.put site W) addr (Deploy.encode addr (Site.account site))
      (Site.context site job.out W addr)
  after : ∀ W addr args C, Initialized product gas job.files W addr args C →
    Execution gi job product gas C
  calls : ∀ C, Installed job.out target.pin C → C.world.callvalue = 0 →
    Execution gi job product gas C

theorem Built.api (h : Built fuel gi target job v) (laws : BackendLaws gi product gas)
    (hg : CanSample target.pin gas) : SourceAPI gi target job v product gas :=
  ⟨fun _ _ _ net => h.source.keySource.init net.calls net.gasFn,
    fun _ _ _ _ net => h.constructor_iff net laws.precompiles,
    fun _ _ _ => h.start laws,fun _ _ _ _ => h.after laws hg,fun _ => h.execute laws hg⟩

/-- The certificate specifies consequences on the actual bytes, with no
generation equation as a field. The separate `Built` witness supplies
provenance, including the particular quotient lowering. -/
structure Correct (gi : GenInput r G₁ G₂ Gₜ) (target : Target) (job : Build) : Prop where
  input : InputOK gi target
  setup : Release.Coherent gi
  supported : SupportedW (job.render gi)
  mode : job.bundle.base.mode = target.mode
  layout : Solidity.callLayout gi = some job.out.out.plan.proofLayout
  pin : Shell.detect job.files.verifier = target.pin
  key : KeyChecked job.files.key job.out.out.plan.vk
  callee : Callee gi job.bundle target.pin job.files.evaluator
  source : ∃ v, Shell.Checked target.pin job.files.verifier v ∧
    Safe job.out.out.plan.vk.runtimeBytes target.pin v ∧
    ∀ {product gas}, BackendLaws gi product gas → CanSample target.pin gas →
      SourceAPI gi target job v product gas

theorem Built.correct (h : Built fuel gi target job v) : Correct gi target job := by
  refine ⟨h.engine.input,h.coherent,h.engine.toPlan.supported h.engine.input.toAccepted,
    h.engine.mode,h.layout,h.parsed.1,h.source.keySource,h.callee,
    v,?_,?_,fun {_ _} => h.api⟩
  · rw [← h.engine.selected.pin]
    exact h.source.shell
  · rw [← h.engine.selected.pin]
    exact h.source.permissions

theorem certified_compiler (h : generate fuel gi target = some job) :
    (∃ v, Built fuel gi target job v) ∧ Correct gi target job :=
  let hg := built h
  ⟨hg,hg.elim fun _ hv => hv.correct⟩

theorem check_exact : check fuel gi target files = true ↔
    ∃! job, generate fuel gi target = some job ∧ job.files = files ∧
      (∃ v, Built fuel gi target job v) ∧ Correct gi target job := by
  rw [check_iff]
  constructor
  · rintro ⟨a,h,e⟩
    exact ⟨a,⟨h,e,certified_compiler h⟩,fun _ q' => Option.some.inj (q'.1.symm.trans h)⟩
  · rintro ⟨a,⟨h,e,_⟩,_⟩
    exact ⟨a,h,e⟩

/-- From supplied source bytes to deployment and quantification in both
directions. For the external placement only, supply its pinned runtime
image at the callee address. No injectivity of the pin is assumed. -/
theorem check_files (h : check fuel gi target files = true) (laws : BackendLaws gi product gas)
    (hg : CanSample target.pin gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : target.pin = Site.pin site) :
    ∃ job C, generate fuel gi target = some job ∧ job.files = files ∧ Correct gi target job ∧
      Initialized product gas files (Site.put site W) addr (Deploy.encode addr (Site.account site)) C ∧
      Execution gi job product gas C ∧
      (∀ π u, u.size = gi.cfg.numInstances →
        (verify gi π u = .ok () ↔ ∃ cd, job.encode gi π u = .ok cd ∧ Accepts product gas files C cd)) ∧
      (∀ cd, Accepts product gas files C cd ↔
        ∃ π u, u.size = gi.cfg.numInstances ∧ job.encode gi π u = .ok cd ∧ verify gi π u = .ok ()) ∧
      (∀ π u cd, job.encode gi π u = .ok cd →
        Exact (fresh C.world cd) (Run product gas files C cd) (verify gi π u = .ok ())) := by
  obtain ⟨job,⟨hc,rfl,_,ok⟩,_⟩ := check_exact.mp h
  obtain ⟨C,init,ex⟩ := start hc laws hg hw ha ready hp
  exact ⟨job,C,hc,rfl,ok,init,ex,ex.native,ex.caller,ex.encoded⟩

theorem check_plain (h : check fuel gi target files = true) (hs : gi.cfg.accumulator = none)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : target.pin = Site.pin site) :
    ∃ job C, generate fuel gi target = some job ∧ job.files = files ∧ Correct gi target job ∧
      Initialized product gas files (Site.put site W) addr (Deploy.encode addr (Site.account site)) C ∧
      PlainExecution gi job product gas C ∧
      (∀ π u, u.size = gi.cfg.numInstances →
        (verifyNative (Gₜ := Gₜ) gi.E Features.solidity (parameters gi) gi.vk u π = .ok () ↔
          ∃ cd, job.encode gi π u = .ok cd ∧ Accepts product gas files C cd)) := by
  obtain ⟨job,C,hc,rfl,ok,init,ex,_⟩ := check_files h laws hg hw ha ready hp
  exact ⟨job,C,hc,rfl,ok,init,ex.plain hs,(ex.plain hs).native⟩


#assert_axioms Built.api [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_plain [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
