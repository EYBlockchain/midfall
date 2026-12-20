import Midfall.Compiler.Decider.Dispatch
import Midfall.Compiler.Decider.Deploy
import Midfall.Compiler.Public.Semantics
import Midfall.Compiler.Evaluator.Public

/-! Instantiate the call semantics directly from the source bundle and installed addresses. -/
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

/-- The evaluator is interpreted from the third file. Its independent
callee uses the code found at the evaluator address for CODESIZE and
CODECOPY. There are no named data segments or immutable variables here. -/
def Context.layout (C : Context) (q : U256) : YulSemantics.EVM.Layout :=
  ⟨C.world.extCodeOf q,fun _ => 0,fun _ => 0,fun _ => 0⟩

def sourceCalls (product : PairingProduct) (files : Files) (C : Context) : ExternalCalls :=
  match files.evaluator, C.evaluator with
  | some src, some q => Evaluator.calls product C.world (C.layout q) q src
  | _, _ => callsOf product

/-- Premises on a concrete source-level call context. A runtime hash
is used only for the Solidity guard. No uniqueness of Keccak is needed. -/
structure Installed (out : CertOut) (p : Shell.Pin) (C : Context) : Prop where
  key : C.world.extCodeOf C.authorized = out.out.plan.vk.runtimeBytes.data.toList
  pinned : Deploy.Accepted p (fresh C.world Bytes.empty).env C.evaluator
  distinct : ∀ q, C.evaluator = some q → accountKey C.authorized ≠ accountKey q
  separate : ∀ q, C.evaluator = some q → Evaluator.Separate q

/-- Only the external STATICCALL path reads GAS. -/
def CanSample (p : Shell.Pin) (gas : ExternalGas) : Prop :=
  p.isSome = true → Evaluator.GasReady gas

theorem can_sample (p : Shell.Pin) (f : EvmState → U256) : CanSample p (.ofFun f) :=
  fun _ => Evaluator.GasReady.ofFun f

theorem network (hg : gas.Functional)
    (sep : ∀ q, C.evaluator = some q → Evaluator.Separate q) :
    Network product (sourceCalls product files C) gas := by
  rw [sourceCalls]
  split
  · rename_i src q _ hq
    exact ⟨Evaluator.extends_calls _ _ _ _,Evaluator.calls_functional _ _ _ _ (sep q hq),hg⟩
  · exact Network.base _ hg

theorem Installed.atCall (h : Installed out p C) (cd : Bytes) :
    Deploy.Accepted p (fresh C.world cd).env C.evaluator := by
  have h' := h.pinned
  cases p <;> cases eq : C.evaluator <;> rw [eq] at h' <;> exact h'

omit [DecidableEq G₂] in
theorem availability (h : Inspected fuel gi b z files v)
    (hef : files.evaluator = z.evaluator)
    (hi : Installed b.base.output z.pin C)
    (hg : CanSample z.pin gas) (product : PairingProduct) (cd : Bytes) :
    Available b z (top (sourceCalls product files C) gas (mainBlock v))
      (locals C.authorized C.evaluator) (fresh C.world cd) := by
  cases z with
  | literal => exact power_ok (h.power rfl)
  | optimized => trivial
  | pinned ext pin src =>
    have hp := hi.atCall cd
    cases hq : C.evaluator with
    | none => rw [hq] at hp; exact hp.elim
    | some q =>
      rw [hq] at hp
      rw [sourceCalls,hef,hq]
      exact ⟨C.world,C.layout q,q,Evaluator.calls_bound _ _ _ _ _ (hi.separate q hq),
        hp,hg rfl,rfl⟩

theorem Built.network (_h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas) (hi : Installed job.out target.pin C) :
    Network product (sourceCalls product job.files C) gas :=
  Decider.network laws.functional hi.separate

theorem Built.method (h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (hi : Installed job.out target.pin C) (hm : Runtime.Method cd) :
    Exact (fresh C.world cd) (assembly (sourceCalls product job.files C) gas v
      C.authorized C.evaluator (fresh C.world cd)) (Raw gi job.out cd) := by
  have pre : Solidity.Call (job.render gi) C.authorized cd (fresh C.world cd) := by
    refine ⟨hm,rfl,⟨hi.key,rfl⟩,?_⟩
    rw [Solidity.fresh_fmp ⟨C.world,C.authorized⟩ cd]
    exact h.engine.constants.2.2.2.2.2.2.1
  have hp := h.engine.selected.pin
  have hf : job.files.evaluator = job.variant.evaluator := by
    rw [h.emitted]
    exact (file_roles ..).1
  exact Decider.method h (h.network laws hi) laws.codec laws.precompiles pre rfl
    (availability h.source hf (hp.symm ▸ hi) (hp.symm ▸ hg) product cd)

#assert_axioms can_sample [propext, Classical.choice, Quot.sound] native []
#assert_axioms network [propext, Classical.choice, Quot.sound] native []
#assert_axioms Installed.atCall [propext, Classical.choice, Quot.sound] native []
#assert_axioms availability [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.method [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
