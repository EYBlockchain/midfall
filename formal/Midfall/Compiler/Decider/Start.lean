import Midfall.Compiler.Decider.Site

/-! Constructing an initialized context for the entire verifier API. -/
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

theorem Built.start (h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : target.pin = Site.pin site) :
    Initialized product gas job.files (Site.put site W) addr (Deploy.encode addr (Site.account site))
      (Site.context site job.out W addr) := by
  let X := Site.context site job.out W addr
  have hi : Installed job.out target.pin X := ready.installed hp job.out W
  have net := h.network laws hi
  have hw' := (Site.value site W).trans hw
  refine ⟨rfl,hi.distinct,hi.separate,_,(h.source.keySource.deposit net.calls net.gasFn).mpr
    ⟨hw',rfl⟩,rfl,?_⟩
  rw [Construct,h.source.shell.detected]
  have hp' : Deploy.Accepted job.variant.pin (fresh X.world Bytes.empty).env X.evaluator := by
    rw [h.engine.selected.pin]
    exact hi.pinned
  exact Deploy.canonical h.source.shell h.source.toLinked net laws.precompiles
    ((Constructor.attached_value ..).trans hw') ha (fun _ hq => (ready.address hq).1)
    (h.source.toLinked.key_guard hi.key rfl) hp'

/-- Constructive source-level installation, then all calls share the
resulting world and the addresses set by the constructor. -/
theorem start (h : generate fuel gi target = some job)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (ready : Site.Ready site addr) (hp : target.pin = Site.pin site) :
    ∃ C, Initialized product gas job.files (Site.put site W) addr
      (Deploy.encode addr (Site.account site)) C ∧ Execution gi job product gas C := by
  obtain ⟨v,hv⟩ := built h
  have hi := hv.start laws hw ha ready hp
  exact ⟨_,hi,hv.after laws hg hi⟩

theorem start_inline (h : generate fuel gi target = some job) (hp : target.pin = none)
    (laws : BackendLaws gi product gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃ C, Initialized product gas job.files W addr (Deploy.encode addr none) C ∧
      Execution gi job product gas C := by
  have hg : CanSample target.pin gas := by simp [CanSample,hp]
  exact start h laws hg hw ha (Site.inline addr) hp


#assert_axioms Built.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms start [propext, Classical.choice, Quot.sound] native []
#assert_axioms start_inline [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
