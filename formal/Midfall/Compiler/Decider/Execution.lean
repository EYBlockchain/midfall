import Midfall.Compiler.Decider.Wire
import Midfall.Compiler.Decider.Calls

/-! Two-way compressed proof transport and backend agreement. -/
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

/-- Non-vacuous operational agreement for every caller and every successful
or unsuccessful encoding at the configured statement arity. -/
structure Execution (gi : GenInput r G₁ G₂ Gₜ) (job : Build) (product : PairingProduct)
    (gas : ExternalGas) (C : Context) : Prop where
  calls : ∀ cd (value : U256), cd.size < 2^36 →
    CallResult job.out job.variant.pin (C.withValue value) cd
      (Run product gas job.files (C.withValue value) cd) (Raw gi job.out cd)
  verifier : ∀ cd, Runtime.Method cd →
    Exact (fresh C.world cd) (Run product gas job.files C cd) (Raw gi job.out cd)
  decoded : ∀ cd, Accepts product gas job.files C cd ↔ Raw gi job.out cd
  native : ∀ π u, u.size = gi.cfg.numInstances →
    (Native gi π u ↔ ∃ cd, job.encode gi π u = .ok cd ∧ Accepts product gas job.files C cd)
  caller : ∀ cd, Accepts product gas job.files C cd ↔
    ∃ π u, u.size = gi.cfg.numInstances ∧ job.encode gi π u = .ok cd ∧ Native gi π u
  encoded : ∀ π u cd, job.encode gi π u = .ok cd →
    Exact (fresh C.world cd) (Run product gas job.files C cd) (Native gi π u)
  failed : ∀ π u e, u.size = gi.cfg.numInstances → job.encode gi π u = .error e → ¬ Native gi π u

theorem Built.execute (h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hi : Installed job.out target.pin C) (hw : C.world.callvalue = 0) :
    Execution gi job product gas C := by
  have corr := h.engine
  have wire := corr.wire
  have codec := laws.codec.toG1CodecLaws
  have raw : ∀ cd, Accepts product gas job.files C cd ↔ Raw gi job.out cd :=
    fun _ => h.raw laws hg hi hw
  refine ⟨?_,fun _ => h.runtime laws hg hi hw,raw,?_,?_,?_,?_⟩
  · intro cd val hs
    rw [corr.selected.pin]
    exact h.calls laws hg (hi.withValue val) hs
  · intro π u hu
    simp only [raw]
    exact transport wire codec corr.schedule corr.input.shape.wf hu
  · intro cd
    exact (raw cd).trans (preimage wire laws.codec)
  · intro π u cd he
    have hm := h.method_of_encoding codec he
    exact (h.runtime laws hg hi hw hm).congr _ (fun _ => Iff.rfl)
      (encoded wire codec (Solidity.arity he) he)
  · intro π u e hu he yes
    obtain ⟨_,he',_⟩ := (transport wire codec corr.schedule corr.input.shape.wf hu).mp yes
    cases he.symm.trans he'

theorem execute (h : generate fuel gi target = some job)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hi : Installed job.out target.pin C) (hw : C.world.callvalue = 0) :
    Execution gi job product gas C := by
  obtain ⟨v,hv⟩ := built h
  exact hv.execute laws hg hi hw

omit [DecidableEq G₂] in
theorem Execution.observe (h : Execution gi job product gas C) (he : job.encode gi π u = .ok cd) :
    (∃! o, Run product gas job.files C cd o) ∧
    ∀ o, Run product gas job.files C cd o →
      (Yes (fresh C.world cd) o ↔ Native gi π u) ∧
      (No (fresh C.world cd) o ↔ ¬ Native gi π u) :=
  let e := h.encoded π u cd he
  ⟨e.unique,fun _ ho => ⟨e.iff _ ho,e.no_iff ho⟩⟩

/-- Agreement across independent builds, even between pinned and unpinned
requests. The acceptance verdict is shared. Error payloads and gas usage
need not be equal. -/
theorem agreement (h : generate fuel gi target = some job)
    (k : generate budget gi' target' = some job')
    (eq : SameInput gi gi')
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hi : Installed job.out target.pin C) (hw : C.world.callvalue = 0)
    (laws' : BackendLaws gi' product' gas') (hg' : CanSample target'.pin gas')
    (hi' : Installed job'.out target'.pin C') (hw' : C'.world.callvalue = 0) :
    (∀ π u, job.encode gi π u = job'.encode gi' π u) ∧
    (∀ cd, Accepts product gas job.files C cd ↔ Accepts product' gas' job'.files C' cd) ∧
    (∀ cd, Runtime.Method cd → ∀ x y,
      Run product gas job.files C cd x → Run product' gas' job'.files C' cd y →
      (Yes (fresh C.world cd) x ↔ Yes (fresh C'.world cd) y) ∧
      (No (fresh C.world cd) x ↔ No (fresh C'.world cd) y)) := by
  obtain ⟨v,hv⟩ := built h
  obtain ⟨v',hv'⟩ := built k
  obtain ⟨_,enc,same⟩ := common hv hv' eq
  have q := hv.execute laws hg hi hw
  have d := hv'.execute laws' hg' hi' hw'
  refine ⟨enc,fun cd => (q.decoded cd).trans ((same cd).trans (d.decoded cd).symm),?_⟩
  intro cd hm x y hx hy
  have ex := q.verifier cd hm
  have ey := d.verifier cd hm
  exact ⟨(ex.iff _ hx).trans ((same cd).trans (ey.iff _ hy).symm),
    (ex.no_iff hx).trans ((same cd).not.trans (ey.no_iff hy).symm)⟩

#assert_axioms Built.execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Execution.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms agreement [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
