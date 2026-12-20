import Midfall.Compiler.Scope.Source

/-!
Deployment and constructor observations on named, parsed sources.
The constructor argument is tied to the key installation address.
The standalone constructor checks the key size and digest. Exact
deployed bytes follow from running the key constructor as well.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs)
open Midfall.CheckedGenerator.Source (Verifier)
open Solidity (Context fresh invalid returns PublicAPI Exact)
open Solidity.Interface (CallResult Terminal)

variable {gas : ExternalGas} {C : Context} {W world : ExecEnv}
  {cd args suffix : Bytes} {out : CertOut} {o : Obs}
  {addr bid : U256} {product : PairingProduct} {res : Constructor.Result}
variable {files other : Files}
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ}

namespace Lookup

structure Initialized (files : Files) (product : PairingProduct) (gas : ExternalGas)
    (W : ExecEnv) (addr : U256) (args : Bytes) (bid : U256) (C : Context) : Prop where
  link : Constructor.decode args = some addr
  pair : PairRun (callsOf product) gas files W addr args C.world
    (.installed C.authorized bid)

structure Deployment (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) (files : Files)
    (product : PairingProduct) (gas : ExternalGas) (W : ExecEnv)
    (addr : U256) (args : Bytes) (bid : U256) (C : Context) : Prop
    extends Initialized files product gas W addr args bid C where
  zero : W.callvalue = 0
  canonical : addr.toNat < 2^160
  bounds : 32 ≤ args.size ∧ args.size ≤ 3936
  pinned : bid = out.out.model.buildId
  authorized : C.authorized = addr
  value : C.world.callvalue = 0
  context : C = Constructor.context out W addr
  key : C.Matches out
  deployed : ∀ cd, Solidity.Deployed (renderOf gi out).pv C.authorized (fresh C.world cd)
  unique : ∀ world res, PairRun (callsOf product) gas files W addr args world res ↔
    world = C.world ∧ res = .installed C.authorized bid

theorem Initialized.iff (h : Checked files) :
    Initialized files product gas W addr args bid C ↔
    Solidity.Interface.Initialized files product gas W addr args bid C := by
  constructor
  · rintro ⟨hd,hp⟩
    exact ⟨hd,by rw [← h.pairs];exact hp⟩
  · rintro ⟨hd,hp⟩
    exact ⟨hd,by rw [h.pairs];exact hp⟩

theorem Deployment.iff (h : Checked files) :
    Deployment gi out files product gas W addr args bid C ↔
    Solidity.Interface.Deployment gi out files product gas W addr args bid C := by
  constructor
  · intro d
    refine ⟨(Initialized.iff h).mp d.toInitialized,d.zero,d.canonical,d.bounds,
      d.pinned,d.authorized,d.value,d.context,d.key,d.deployed,?_⟩
    rw [← h.pairs]
    exact d.unique
  · intro d
    refine ⟨(Initialized.iff h).mpr d.toInitialized,d.zero,d.canonical,d.bounds,
      d.pinned,d.authorized,d.value,d.context,d.key,d.deployed,?_⟩
    rw [h.pairs]
    exact d.unique

end Lookup

namespace SourceAPI

open Lookup (KeyInit KeyRun ConstructorRun PairRun Initialized Deployment)

theorem keyInit (h : SourceAPI gi out files product gas) :
    KeyInit (callsOf product) gas files.2 W o ↔ o = Solidity.Interface.keyOutput out W := by
  rw [h.scope.key_init]
  exact h.lowered.keyInit

theorem keyState (h : SourceAPI gi out files product gas) :
    ∃ x, (∀ y, KeyInit (callsOf product) gas files.2 W y ↔ y = x) ∧
      x.outcome = .halt ∧ x.worldUnchanged (fresh W Bytes.empty) ∧ x.state.logs = [] ∧
      x.state.halted = some (if W.callvalue ≠ 0 then (.revert,[])
        else (.ret,out.out.plan.vk.runtimeBytes.data.toList)) := by
  rw [h.scope.key_init]
  exact h.lowered.keyState

theorem keyRun (h : SourceAPI gi out files product gas) {code : List UInt8} :
    KeyRun (callsOf product) gas files.2 W code ↔
    W.callvalue = 0 ∧ code = out.out.plan.vk.runtimeBytes.data.toList := by
  rw [h.scope.key_run]
  exact h.lowered.keyRun

theorem sourceKeyBytes (h : SourceAPI gi out files product gas) {code : List UInt8}
    (run : KeyRun (callsOf product) gas files.2 W code) :
    code = 254 :: Source.Key.bytes (Source.Key.words out.out.plan.vk) ∧
    code.length = out.out.plan.vk.runtimeLen ∧ code.length < 2^200 := by
  rw [h.scope.key_run] at run
  exact h.lowered.sourceKeyBytes run

theorem keyBytes (h : SourceAPI gi out files product gas) {code : List UInt8}
    (hd : Source.Key.deploymentCheck files.2 out.out.plan.vk = true)
    (run : KeyRun (callsOf product) gas files.2 W code) :
    code = 254 :: Source.Key.bytes (Source.Key.words out.out.plan.vk) ∧
    code.length = out.out.plan.vk.runtimeLen ∧ code.length ≤ 24576 := by
  obtain ⟨image,len,_⟩ := h.sourceKeyBytes run
  exact ⟨image,len,len.symm ▸ (Source.Key.deployment_checked hd).1⟩

theorem constructorResult (h : SourceAPI gi out files product gas) :
    ConstructorRun (callsOf product) gas files.1 W args res ↔
      res = Solidity.Interface.creation out W args := by
  rw [h.scope.constructors]
  exact h.lowered.constructorResult

theorem constructorTotal (h : SourceAPI gi out files product gas) (W : ExecEnv) (args : Bytes) :
    ∃! res, ConstructorRun (callsOf product) gas files.1 W args res := by
  rw [h.scope.constructors]
  exact h.lowered.constructorTotal W args

theorem install (h : SourceAPI gi out files product gas) :
    ConstructorRun (callsOf product) gas files.1 W args (.installed addr bid) ↔
      W.callvalue = 0 ∧ args.size ≤ 3936 ∧ Constructor.decode args = some addr ∧
      Solidity.Interface.AcceptsKey out W addr ∧ bid = out.out.model.buildId := by
  rw [h.scope.constructors]
  exact h.lowered.install

theorem pairedRaw (h : SourceAPI gi out files product gas) :
    PairRun (callsOf product) gas files W addr args world res ↔
      W.callvalue = 0 ∧ world = (Constructor.context out W addr).world ∧
      res = Solidity.Interface.creation out world args := by
  rw [h.scope.pairs]
  exact h.lowered.pairedRaw

theorem pairedTotal (h : SourceAPI gi out files product gas)
    (hw : W.callvalue = 0) (addr : U256) (args : Bytes) :
    ∃! wr : ExecEnv × Constructor.Result,
      PairRun (callsOf product) gas files W addr args wr.1 wr.2 := by
  rw [h.scope.pairs]
  exact h.lowered.pairedTotal hw addr args

theorem initialized (h : SourceAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C) :
    Deployment gi out files product gas W addr args bid C :=
  (Deployment.iff h.scope).mpr (h.lowered.initialized ((Initialized.iff h.scope).mp hi))

theorem deployArgs (h : SourceAPI gi out files product gas) (hw : W.callvalue = 0)
    (hd : Constructor.decode args = some addr) (hs : args.size ≤ 3936) :
    Deployment gi out files product gas W addr args out.out.model.buildId
      (Constructor.context out W addr) :=
  (Deployment.iff h.scope).mpr (h.lowered.deployArgs hw hd hs)

theorem deploy (h : SourceAPI gi out files product gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    Deployment gi out files product gas W addr (wordToBytesBE addr)
      out.out.model.buildId (Constructor.context out W addr) :=
  (Deployment.iff h.scope).mpr (h.lowered.deploy hw ha)

theorem deploySuffix (h : SourceAPI gi out files product gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) (hs : suffix.size ≤ 3904) :
    Deployment gi out files product gas W addr (wordToBytesBE addr ++ suffix)
      out.out.model.buildId (Constructor.context out W addr) :=
  (Deployment.iff h.scope).mpr (h.lowered.deploySuffix hw ha hs)

#assert_axioms Lookup.Initialized.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Lookup.Deployment.iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyInit [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyState [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms sourceKeyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorResult [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms install [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairedRaw [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairedTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms deployArgs [propext, Classical.choice, Quot.sound] native []
#assert_axioms deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms deploySuffix [propext, Classical.choice, Quot.sound] native []

end SourceAPI

end Midfall.CheckedGenerator.Scope

