import Midfall.Compiler.Decider.Start
import Midfall.Compiler.Public.Setup
import Midfall.Compiler.Evaluator.Public

/-! Checking the shared setup and every separate evaluator. -/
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

/-- Both quotient lowerings recover their SRS checks from the same key builder. -/
theorem Lowered.base {a : Solidity.Artifact} (h : Lowered gi a) : Release.Base gi a.output := by
  cases h with
  | qvm hp =>
    cases hp with
    | original hg =>
      obtain ⟨raw,_,hr,hv,hf,_⟩ := generate_spec hg
      obtain ⟨vk,hk⟩ := generateVk_base hv
      exact ⟨raw,vk,hr,hk,hf⟩
    | relative hg =>
      obtain ⟨raw,vk,_,hr,hk,_,hf,_⟩ := hg.lowering
      exact ⟨raw,vk,hr,hk,hf⟩
  | direct hp _ _ =>
    obtain ⟨raw,hr,hv,hf⟩ := hp.key
    unfold generateVkDirect at hv
    obtain ⟨vk,hk,_⟩ := Midfall.Generator.Certified.cert_except_bind_ok hv
    exact ⟨raw,vk,hr,hk,hf⟩

/-- A third file exists exactly for a pinned callee. Its closed fallback
and every call to it are interpreted from these bytes. -/
def Callee (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) :
    Shell.Pin → Option Bytes → Prop
  | none, none => True
  | some _, some src => ∃ ext q,
    Evaluator.render (unpinned b.base.output) = some src ∧
    Evaluator.render b.base.output = some src ∧
    Evaluator.Certificate 1024 gi.vk b.base.output b.reads b.pieces ext src q ∧
    Evaluator.PublicAPI b.base.output ext q src
  | _, _ => False

omit [DecidableEq G₂] in
theorem Evaluated.callee (h : Evaluated fuel gi b z) (sel : Selected b target z) :
    Callee gi b target.pin z.evaluator := by
  cases sel with
  | vm | direct | optimized => trivial
  | external _ he hs =>
    cases h with
    | pinned cert _ _ => exact ⟨_,_,he,hs,cert,cert.toShell.publicAPI⟩

theorem Built.callee (h : Built fuel gi target job v) :
    Callee gi job.bundle target.pin job.files.evaluator := by
  rw [h.emitted,(file_roles ..).1]
  exact h.engine.verified.callee h.engine.selected

theorem Built.keyBytes (h : Built fuel gi target job v) :
    job.files.key = job.bundle.base.files.2 := by
  rw [h.emitted,(file_roles ..).2]

theorem Built.coherent (h : Built fuel gi target job v) :
    Release.Coherent gi := h.engine.lowered.base.coherent

theorem fingerprint {fuel' : Nat} {t' : Target} {job' : Build}
    (h : generate fuel gi target = some job) (h' : generate fuel' gi t' = some job') :
    job.out.fingerprint = job'.out.fingerprint := by
  obtain ⟨_,x⟩ := built h
  obtain ⟨_,y⟩ := built h'
  exact x.engine.lowered.base.same_fingerprint y.engine.lowered.base


#assert_axioms Lowered.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Evaluated.callee [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.callee [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.keyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms fingerprint [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
