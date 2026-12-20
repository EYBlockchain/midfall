import Midfall.Compiler.Decider.Runtime

/-! Constructor and verification-key semantics on the supplied files. -/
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

theorem KeyChecked.lookup {vk : Halo2VerifyingKey} (h : KeyChecked src vk) :
    KeyBody c gas src s exit t ↔ Source.Key.Runs c gas src s exit t := by
  obtain ⟨k,_,hp,_,hresolved⟩ := h.syntaxOK
  simp only [KeyBody,Source.Key.Runs,hp,Option.some.injEq,exists_eq_left',hresolved.block]

theorem KeyChecked.init (h : KeyChecked src out.out.plan.vk)
    (hc : c.Functional) (hg : gas.Functional) :
    KeyInit c gas src W o ↔ o = keyOutput out W := by
  unfold KeyInit keyOutput
  dsimp only
  split_ifs
  · exact and_iff_right ⟨_,(Source.Key.checked h.runtime).2⟩
  · rw [h.lookup,Source.Key.runs_iff h.runtime hc hg]
    constructor
    · cases o
      rintro ⟨rfl,rfl,_⟩
      rfl
    · rintro rfl
      exact ⟨rfl,rfl,Source.Key.deposited _ _⟩

theorem KeyChecked.deposit {vk : Halo2VerifyingKey} (h : KeyChecked src vk)
    (hc : c.Functional) (hg : gas.Functional) :
    KeyRun c gas src W code ↔ W.callvalue = 0 ∧ code = vk.runtimeBytes.data.toList := by
  simp only [KeyRun,h.lookup]
  exact Constructor.key_iff h.runtime hc hg

omit [DecidableEq G₂] in
theorem Linked.key_guard (h : Linked gi b z v)
    (key : s.env.extCodeOf addr = b.base.output.out.plan.vk.runtimeBytes.data.toList)
    (hash : s.env.keccakOf = Bridge.hashOfBytes keccak256) : Constructor.Guard v s addr := by
  have hn : (s.env.extCodeOf addr).length ≠ 0 := by
    rw [key,VkWindow.runtimeBytes_length]
    omega
  constructor
  · rw [key,VkWindow.runtimeBytes_length,h.header.2.1,Halo2VerifyingKey.runtimeLen,
      show vkRuntimePrefixLen = 1 by rfl,Nat.add_comm]
  · rw [VkClean.projectedCodeHash_eq_keccak _ _ hn,hash,key,h.header.2.2.1]
    simp [Bridge.hashOfBytes,expectedVkCodehashOf]

/-- The pin is selected by the verifier itself. -/
def Construct (c : ExternalCalls) (gas : ExternalGas) (src : Bytes)
    (W : ExecEnv) (args : Bytes) (res : Deploy.Result) :=
  Deploy.Run c gas (Shell.detect src) src W args res

theorem Built.constructor_iff (h : Built fuel gi target job v)
    (net : Network product c gas) (he : Constructor.Honest gi product) :
    Construct c gas job.files.verifier W args res ↔ res = Deploy.predict target.pin v W args := by
  rw [Construct,h.source.shell.detected,Deploy.run_iff h.source.shell h.source.toLinked net he,
    Deploy.evaluate,h.source.shell.parsed,Option.map_some,Option.some.injEq,h.engine.selected.pin,eq_comm]

theorem Built.install_iff (h : Built fuel gi target job v)
    (net : Network product c gas) (he : Constructor.Honest gi product) :
    Construct c gas job.files.verifier W args (.deployed addr qe) ↔ W.callvalue = 0 ∧
      args.size ≤ Deploy.limit target.pin ∧ Deploy.decode target.pin args = some (addr,qe) ∧
      Constructor.Guard v (fresh W Bytes.empty) addr ∧
      Deploy.Accepted target.pin (fresh W Bytes.empty).env qe := by
  rw [Construct,h.source.shell.detected,Deploy.install_iff h.source.shell h.source.toLinked net he,
    h.engine.selected.pin]

#assert_axioms KeyChecked.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms KeyChecked.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms KeyChecked.deposit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Linked.key_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.constructor_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Built.install_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
