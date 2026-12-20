import Midfall.Compiler.Decider.Key
import Midfall.Compiler.Decider.Execution

/-! Executing both constructors and reusing their actual results in every call. -/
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

/-- The actual key constructor supplies the account code seen by the
verifier constructor. The initial world may already contain an evaluator. -/
def PairRun (c : ExternalCalls) (gas : ExternalGas) (files : Files)
    (W : ExecEnv) (addr : U256) (args : Bytes) (world : ExecEnv) (res : Deploy.Result) :=
  ∃ code, KeyRun c gas files.key W code ∧ world = attached W addr code ∧
    Construct c gas files.verifier world args res

/-- Binding between a successful source deployment and later calls. An
external callee has its own account, distinct from the data contract and
the precompiles. There is no native verifier or code generator here. -/
structure Initialized (product : PairingProduct) (gas : ExternalGas) (files : Files)
    (W : ExecEnv) (addr : U256) (args : Bytes) (C : Context) : Prop where
  auth : C.authorized = addr
  distinct : ∀ q, C.evaluator = some q → accountKey addr ≠ accountKey q
  separate : ∀ q, C.evaluator = some q → Evaluator.Separate q
  run : PairRun (sourceCalls product files C) gas files W addr args C.world
    (.deployed addr C.evaluator)

theorem Built.pair_iff (h : Built fuel gi target job v)
    (net : Network product c gas) (he : Constructor.Honest gi product) :
    PairRun c gas job.files W addr args world res ↔
      W.callvalue = 0 ∧ world = attached W addr job.out.out.plan.vk.runtimeBytes.data.toList ∧
      res = Deploy.predict target.pin v world args := by
  simp only [PairRun,h.source.keySource.deposit net.calls net.gasFn,
    h.constructor_iff net he]
  exact ⟨fun ⟨_,⟨hw,rfl⟩,eq,hr⟩ => ⟨hw,eq,hr⟩,fun ⟨hw,eq,hr⟩ => ⟨_,⟨hw,rfl⟩,eq,hr⟩⟩

theorem Built.initialized (h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas)
    (init : Initialized product gas job.files W addr args C) :
    Installed job.out target.pin C ∧ C.world.callvalue = 0 ∧
    args.size ≤ Deploy.limit target.pin ∧ Deploy.decode target.pin args = some (addr,C.evaluator) := by
  have net := Decider.network (product := product) (files := job.files)
    laws.functional init.separate
  obtain ⟨code,hk,eq,hv⟩ := init.run
  obtain ⟨_,rfl⟩ := (h.source.keySource.deposit net.calls net.gasFn).mp hk
  obtain ⟨hw,hs,hd,_,hp⟩ := (h.install_iff net laws.precompiles).mp hv
  refine ⟨⟨?_,hp,?_,init.separate⟩,hw,hs,hd⟩
  · rw [eq,init.auth]
    exact Constructor.attached_code ..
  · rw [init.auth]
    exact init.distinct

theorem Built.after (h : Built fuel gi target job v)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (init : Initialized product gas job.files W addr args C) :
    Execution gi job product gas C :=
  let hi := h.initialized laws init
  h.execute laws hg hi.1 hi.2.1

theorem after (h : generate fuel gi target = some job)
    (laws : BackendLaws gi product gas) (hg : CanSample target.pin gas)
    (init : Initialized product gas job.files W addr args C) :
    Execution gi job product gas C := by
  obtain ⟨v,hv⟩ := built h
  exact hv.after laws hg init


#assert_axioms Built.pair_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.after [propext, Classical.choice, Quot.sound] native []
#assert_axioms after [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
