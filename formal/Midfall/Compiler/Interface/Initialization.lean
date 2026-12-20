import Midfall.Compiler.Interface.Key
import Midfall.Compiler.Interface.Construction

/-!
Link the constructor argument to the address supplied by the installer.
The successful pair determines both the immutable context and the
exact deployed key bytes, without a hash injectivity premise.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs WorldEq Dialect)
open Midfall.CheckedGenerator.Direct (word)
open Midfall.CheckedGenerator.Source (Body Verifier)

variable {c : ExternalCalls} {gas : ExternalGas} {C : Context} {W world : ExecEnv}
  {cd src args suffix : Bytes} {v : Verifier} {out : CertOut} {o : Obs}
  {addr bid : U256} {product : PairingProduct} {res : Constructor.Result}
variable {files other : Parity.Files}
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ}

namespace Interface

/-- The verifier constructor received the key's installation address
and both constructors actually ran to successful completion. -/
structure Initialized (files : Parity.Files) (product : PairingProduct) (gas : ExternalGas)
    (W : ExecEnv) (addr : U256) (args : Bytes) (bid : U256) (C : Context) : Prop where
  link : Constructor.decode args = some addr
  pair : Constructor.PairRun (callsOf product) gas files W addr args C.world
    (.installed C.authorized bid)

theorem Initialized.transfer (h : Initialized files product gas W addr args bid C)
    (same : Parity.SameFiles files other) :
    Initialized other product gas W addr args bid C :=
  ⟨h.link,same.pair_run.mp h.pair⟩

structure Deployment (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) (files : Parity.Files)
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
  deployed : ∀ cd, Deployed (renderOf gi out).pv C.authorized (fresh C.world cd)
  unique : ∀ world res, Constructor.PairRun (callsOf product) gas files W addr args world res ↔
    world = C.world ∧ res = .installed C.authorized bid

theorem Deployment.transfer (h : Deployment gi out files product gas W addr args bid C)
    (same : Parity.SameFiles files other) :
    Deployment gi out other product gas W addr args bid C :=
  ⟨h.toInitialized.transfer same,h.zero,h.canonical,h.bounds,h.pinned,h.authorized,h.value,
    h.context,h.key,h.deployed,fun w r => same.pair_run.symm.trans (h.unique w r)⟩

end Interface

namespace PublicAPI

open Interface (Initialized Deployment)

theorem paired (h : PublicAPI gi out files product gas) :
    Constructor.PairRun (callsOf product) gas files W addr args world res ↔
      W.callvalue = 0 ∧ world = (Constructor.context out W addr).world ∧
      Constructor.Run (callsOf product) gas files.1 world args res := by
  constructor
  · rintro ⟨code,hk,he,hr⟩
    obtain ⟨hw,rfl⟩ := h.keyRun.mp hk
    exact ⟨hw,he,hr⟩
  · rintro ⟨hw,he,hr⟩
    exact ⟨_,h.keyRun.mpr ⟨hw,rfl⟩,he,hr⟩

theorem pairedRaw (h : PublicAPI gi out files product gas) :
    Constructor.PairRun (callsOf product) gas files W addr args world res ↔
      W.callvalue = 0 ∧ world = (Constructor.context out W addr).world ∧
      res = Interface.creation out world args := by
  rw [h.paired,h.constructorResult]

theorem pairedPaid (h : PublicAPI gi out files product gas) (hw : W.callvalue ≠ 0) :
    ¬ Constructor.PairRun (callsOf product) gas files W addr args world res :=
  fun hr => hw (h.paired.mp hr).1

theorem pairedTotal (h : PublicAPI gi out files product gas) (hw : W.callvalue = 0) (addr : U256) (args : Bytes) :
    ∃! wr : ExecEnv × Constructor.Result,
      Constructor.PairRun (callsOf product) gas files W addr args wr.1 wr.2 := by
  let E := (Constructor.context out W addr).world
  refine ⟨(E,Interface.creation out E args),h.pairedRaw.mpr ⟨hw,rfl,rfl⟩,?_⟩
  rintro ⟨world,res⟩ hr
  obtain ⟨_,he,hres⟩ := h.pairedRaw.mp hr
  dsimp only at he hres
  subst world res
  rfl

theorem pairedArgs (h : PublicAPI gi out files product gas)
    (hd : Constructor.decode args = some addr) (hs : args.size ≤ 3936) :
    Constructor.PairRun (callsOf product) gas files W addr args world res ↔
      W.callvalue = 0 ∧ world = (Constructor.context out W addr).world ∧
      res = .installed addr out.out.model.buildId := by
  rw [h.paired]
  apply and_congr_right
  intro hw
  apply and_congr_right
  intro he
  have hi : Constructor.Run (callsOf product) gas files.1 world args
      (.installed addr out.out.model.buildId) := by
    rw [he,h.install]
    exact ⟨(Constructor.context_value _ _ _).trans hw,hs,hd,
      Interface.accepts_exact (Constructor.matchesContext _ _ _),rfl⟩
  rw [h.constructorResult,← h.constructorResult.mp hi]

theorem initialized (h : PublicAPI gi out files product gas)
    (init : Initialized files product gas W addr args bid C) :
    Deployment gi out files product gas W addr args bid C := by
  obtain ⟨hw,he,hr⟩ := h.paired.mp init.pair
  obtain ⟨hv,hs,ha,_,hb⟩ := h.install.mp hr
  obtain ⟨hl,haddr,hd⟩ := Constructor.decoded init.link
  have hc : C.authorized = addr := Option.some.inj (ha.symm.trans init.link)
  have exactC : C = Constructor.context out W addr := by
    cases C
    simp only at he hc
    subst_vars
    rfl
  refine ⟨init,hw,hd ▸ haddr,⟨hl,hs⟩,hb,hc,hv,exactC,?_,?_,?_⟩
  · rw [exactC]
    exact Constructor.matchesContext _ _ _
  · intro cd
    rw [exactC]
    exact Constructor.context_deployed (out := out) (W := W) (addr := addr) rfl
  · intro world res
    rw [h.pairedArgs init.link hs,and_iff_right hw,hc,hb,he]

theorem deployArgs (h : PublicAPI gi out files product gas) (hw : W.callvalue = 0)
    (hd : Constructor.decode args = some addr) (hs : args.size ≤ 3936) :
    Deployment gi out files product gas W addr args out.out.model.buildId
      (Constructor.context out W addr) :=
  h.initialized ⟨hd,(h.pairedArgs hd hs).mpr ⟨hw,rfl,rfl⟩⟩

theorem deploy (h : PublicAPI gi out files product gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    Deployment gi out files product gas W addr (wordToBytesBE addr) out.out.model.buildId
      (Constructor.context out W addr) :=
  h.deployArgs hw (Constructor.canonical ha) (by rw [wordToBytesBE_size];decide)

theorem deploySuffix (h : PublicAPI gi out files product gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (hs : suffix.size ≤ 3904) :
    Deployment gi out files product gas W addr (wordToBytesBE addr ++ suffix)
      out.out.model.buildId (Constructor.context out W addr) :=
  h.deployArgs hw (by rw [Constructor.decode_suffix,ite_eq_left ha])
    (by rw [ByteArray.size_append,wordToBytesBE_size];omega)

#assert_axioms Interface.Initialized.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms Interface.Deployment.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairedRaw [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairedPaid [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairedTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairedArgs [propext, Classical.choice, Quot.sound] native []
#assert_axioms initialized [propext, Classical.choice, Quot.sound] native []
#assert_axioms deployArgs [propext, Classical.choice, Quot.sound] native []
#assert_axioms deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms deploySuffix [propext, Classical.choice, Quot.sound] native []

end PublicAPI

end Midfall.CheckedGenerator.Solidity

