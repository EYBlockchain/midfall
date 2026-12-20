import Midfall.Compiler.Decider.Runtime

/-! Every entry point, including calls with nonzero value and malformed calldata. -/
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

def Context.withValue (C : Context) (value : U256) : Context :=
  {C with world := {C.world with callvalue := value}}

theorem Installed.withValue (h : Installed out p C) (value : U256) :
    Installed out p (C.withValue value) := by
  refine ⟨h.key,?_,h.distinct,h.separate⟩
  have hp := h.pinned
  change Deploy.Accepted p _ C.evaluator
  cases p <;> cases eq : C.evaluator <;> rw [eq] at hp <;> exact hp

theorem dispatch_pinned {value : U256} (h : dispatch p value cd = .evaluator) :
    p.isSome = true := by
  rw [dispatch] at h
  split at h <;> try contradiction
  split at h
  · exact (by assumption : value = 0 ∧ p.isSome ∧ bytesTake cd 0 4 = some quotientSelector).2.1
  · contradiction

def other (out : CertOut) (p : Shell.Pin) (C : Context) (cd : Bytes) : Obs :=
  let s := fresh C.world cd
  match dispatch p C.world.callvalue cd with
  | .buildId => returns s out.out.model.buildId
  | .authorized => returns s C.authorized
  | .evaluator => returns s (C.evaluator.getD 0)
  | _ => invalid s

theorem Built.other (h : Built fuel gi target job v) (hi : Installed job.out target.pin C)
    (hn : dispatch target.pin C.world.callvalue cd ≠ .verify) :
    Run product gas job.files C cd o ↔ o = Decider.other job.out target.pin C cd := by
  have hb : word v.head.buildId = job.out.out.model.buildId := by
    rw [h.source.header.2.2.2.1]
    simp [word]
  rw [h.invoke_iff]
  cases he : dispatch target.pin C.world.callvalue cd with
  | verify => exact (hn he).elim
  | evaluator =>
    have hp := hi.pinned.shape.symm.trans (dispatch_pinned he)
    obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hp
    simp [invoke,Decider.other,he,hq]
  | buildId | authorized | reject => simp only [invoke,Decider.other,he,hb]

/-- All getters, unknown selectors and calls with value have a unique
byte-for-byte result. The verifier entry has a unique decision. -/
def CallResult (out : CertOut) (p : Shell.Pin) (C : Context) (cd : Bytes)
    (runs : Obs → Prop) (accept : Prop) : Prop :=
  if C.world.callvalue = 0 ∧ bytesTake cd 0 4 = some fnSigVerifyProof then
    Exact (fresh C.world cd) runs accept
  else ∀ o, runs o ↔ o = other out p C cd

def Terminal (C : Context) (cd : Bytes) (runs : Obs → Prop) : Prop :=
  ∃ o, (∀ x, runs x ↔ x = o) ∧ o.outcome = .halt ∧
    o.worldUnchanged (fresh C.world cd) ∧ o.state.logs = []

theorem other_terminal (out : CertOut) (p : Shell.Pin) (C : Context) (cd : Bytes) :
    (other out p C cd).outcome = .halt ∧
    (other out p C cd).worldUnchanged (fresh C.world cd) := by
  unfold other
  dsimp only
  split <;> simp [invalid,returns,Obs.worldUnchanged,WorldEq]

theorem CallResult.terminal {runs : Obs → Prop} {accept : Prop}
    (h : CallResult out p C cd runs accept) : Terminal C cd runs := by
  unfold CallResult at h
  split at h
  · obtain ⟨x,hr,he|he⟩ := h
    all_goals exact ⟨x,hr,he.2.1,he.2.2.2,he.2.2.2.2.2.1.symm⟩
  · have ht := other_terminal out p C cd
    exact ⟨_,h,ht.1,ht.2,ht.2.2.2.1.symm⟩

theorem Built.calls (h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hi : Installed job.out target.pin C) (hs : cd.size < 2^36) :
    CallResult job.out target.pin C cd (Run product gas job.files C cd) (Raw gi job.out cd) := by
  unfold CallResult
  split
  · rename_i hv
    exact h.runtime laws hg hi hv.1 ⟨hv.2,hs⟩
  · rename_i hn
    exact fun _ => h.other hi fun hv => hn ⟨(dispatch_iff.mp hv).1,(dispatch_iff.mp hv).2.1⟩

#assert_axioms Installed.withValue [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch_pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.other [propext, Classical.choice, Quot.sound] native []
#assert_axioms CallResult.terminal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.calls [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
