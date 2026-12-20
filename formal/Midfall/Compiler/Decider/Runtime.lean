import Midfall.Compiler.Decider.Context
import Midfall.Compiler.Decider.Detect
import Midfall.Compiler.Acceptance
import Midfall.Compiler.Interface.Dispatch

/-! Named source semantics for the exact pair or triple, and arbitrary proof calls. -/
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

/-- Operational semantics of the actual bytes. Header detection reads
the optional pin from source. Nothing here refers to a compiler input,
plan, arithmetic model, or intended verifier verdict. -/
def Run (product : PairingProduct) (gas : ExternalGas) (files : Files)
    (C : Context) (cd : Bytes) (o : Obs) : Prop :=
  let p := Shell.detect files.verifier
  ∃ v, Shell.verifier p files.verifier = some v ∧
    invoke (sourceCalls product files C) gas p v C cd o

theorem Built.parsed (h : Built fuel gi target job v) :
    Shell.detect job.files.verifier = target.pin ∧
    Shell.verifier target.pin job.files.verifier = some v := by
  rw [← h.engine.selected.pin]
  exact ⟨h.source.shell.detected,h.source.shell.parsed⟩

theorem Built.invoke_iff (h : Built fuel gi target job v) :
    Run product gas job.files C cd o ↔
      invoke (sourceCalls product job.files C) gas target.pin v C cd o := by
  simp only [Run,h.parsed.1,h.parsed.2,Option.some.injEq,exists_eq_left']

theorem Built.invalid (h : Built fuel gi target job v)
    (hs : dispatch target.pin C.world.callvalue cd = .reject) :
    Run product gas job.files C cd o ↔ o = Solidity.invalid (fresh C.world cd) := by
  simp only [h.invoke_iff,invoke,hs]

theorem Built.malformed (h : Built fuel gi target job v) (hm : Runtime.Method cd)
    (bad : ¬Bounds cd) (hw : C.world.callvalue = 0) :
    Exact (fresh C.world cd) (Run product gas job.files C cd) (Raw gi job.out cd) := by
  have hs : dispatch target.pin C.world.callvalue cd = .reject := by
    rw [hw,dispatch_method hm,ite_eq_right bad]
  refine ⟨_,fun _ => h.invalid hs,.inr ⟨?_,Solidity.invalid_no _⟩⟩
  rintro ⟨ms,iw,inst,hdec,hi,_⟩
  apply bad
  apply Solidity.bounds_of_envelope (l := (renderOf gi job.out).plan.proofLayout)
    (n := (renderOf gi job.out).cfg.numInstances)
    _ hm.2
  by_contra hf
  rw [Stage.decodeCalldata_eq_raw,Stage.rawDecode,ite_eq_right hf] at hdec
  cases hdec

theorem Built.runtime (h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hi : Installed job.out target.pin C) (hw : C.world.callvalue = 0)
    (hm : Runtime.Method cd) :
    Exact (fresh C.world cd) (Run product gas job.files C cd) (Raw gi job.out cd) := by
  by_cases hb : Bounds cd
  · have hs := (dispatch_iff (p := target.pin)).mpr ⟨hw,hm.1,hb⟩
    apply (h.method laws hg hi hm).finish
    intro obs
    simp only [h.invoke_iff,invoke,hs]
  · exact h.malformed hm hb hw

/-- Method acceptance includes existence and every observation. A getter
returning an address equal to one is excluded at dispatch. -/
def Accepts (product : PairingProduct) (gas : ExternalGas) (files : Files)
    (C : Context) (cd : Bytes) : Prop :=
  Runtime.Method cd ∧ (∃ o, Run product gas files C cd o) ∧
    ∀ o, Run product gas files C cd o → Yes (fresh C.world cd) o

omit [DecidableEq G₂] in
theorem raw_method (h : Fits gi b.base) (ok : Raw gi b.base.output cd) : Runtime.Method cd := by
  obtain ⟨ms,iw,_,hd,_⟩ := ok
  refine ⟨(decodeCalldata_facts _ _ _ _ _ _ hd).1, ?_⟩
  rw [LoweringV3.cdSize_of_decodes (p := r) _ _ _ _ _ _ hd]
  exact h.size

theorem Built.raw (h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hi : Installed job.out target.pin C) (hw : C.world.callvalue = 0) :
    Accepts product gas job.files C cd ↔ Raw gi job.out cd := by
  constructor
  · rintro ⟨hm,⟨x,hx⟩,yes⟩
    exact ((h.runtime laws hg hi hw hm).iff _ hx).mp (yes _ hx)
  · intro ok
    have hm := raw_method h.engine.toFits ok
    have hx := h.runtime laws hg hi hw hm
    exact ⟨hm,hx.unique.exists,fun _ hr => (hx.iff _ hr).mpr ok⟩

#assert_axioms Built.parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.invoke_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.invalid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_method [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.raw [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
