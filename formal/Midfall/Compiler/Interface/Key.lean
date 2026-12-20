import Midfall.Compiler.Interface.Contract

/-!
The recognized key contract has a nonpayable constructor with no
parameters. The successful observation records the actual EVM halt
and payload before the separate code-installation step.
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

def KeyInit (c : ExternalCalls) (gas : ExternalGas) (src : Bytes) (W : ExecEnv) (o : Obs) : Prop :=
  if W.callvalue ≠ 0 then (∃ b, Source.key src = some b) ∧ o = invalid (fresh W Bytes.empty)
  else Source.Key.Runs c gas src (fresh W Bytes.empty) o.outcome o.state

def keyOutput (out : CertOut) (W : ExecEnv) : Obs :=
  let st := fresh W Bytes.empty
  if W.callvalue ≠ 0 then invalid st
  else ⟨Source.Key.finalState out.out.plan.vk st,.halt⟩

private theorem fill_world (words : List Word256) (p : Nat) (s : EvmState) :
    WorldEq s (Source.Key.fill words p s) := by
  induction words generalizing p s with
  | nil => exact WorldEq.refl s
  | cons x xs ih =>
    rw [Source.Key.fill]
    exact (show WorldEq s (Source.Key.put s p x) from WorldEq.refl s).trans (ih _ _)

theorem key_world (vk : Halo2VerifyingKey) (s : EvmState) :
    WorldEq s (Source.Key.finalState vk s) :=
  (show WorldEq s (Source.Key.mark s 128) from WorldEq.refl s).trans
    (fill_world (Source.Key.words vk) 129 _)

theorem key_output (out : CertOut) (W : ExecEnv) :
    let o := keyOutput out W
    o.outcome = .halt ∧ o.worldUnchanged (fresh W Bytes.empty) ∧ o.state.logs = [] ∧
    o.state.halted = some (if W.callvalue ≠ 0 then (.revert,[])
      else (.ret,out.out.plan.vk.runtimeBytes.data.toList)) := by
  dsimp only [keyOutput]
  split_ifs
  · exact ⟨rfl,WorldEq.refl _,rfl,rfl⟩
  · have hw := key_world out.out.plan.vk (fresh W Bytes.empty)
    exact ⟨rfl,hw,hw.2.2.1.symm,Source.Key.deposited _ _⟩

theorem key_transfer (same : Parity.SameFiles files other) :
    KeyInit c gas files.2 W o ↔ KeyInit c gas other.2 W o := by
  unfold KeyInit
  rw [same.key.parsed,same.key_runs]

end Interface

namespace PublicAPI

open Interface (KeyInit keyOutput)

theorem keyInit (h : PublicAPI gi out files product gas) :
    KeyInit (callsOf product) gas files.2 W o ↔ o = keyOutput out W := by
  unfold KeyInit keyOutput
  dsimp only
  split_ifs
  · exact and_iff_right ⟨_,(Source.Key.checked h.keyChecked).2⟩
  · rw [h.key]
    constructor
    · cases o
      rintro ⟨rfl,rfl,_⟩
      rfl
    · rintro rfl
      exact ⟨rfl,rfl,Source.Key.deposited _ _⟩

theorem keyPaid (h : PublicAPI gi out files product gas) (hw : W.callvalue ≠ 0) :
    KeyInit (callsOf product) gas files.2 W o ↔ o = invalid (fresh W Bytes.empty) := by
  rw [h.keyInit,keyOutput,ite_eq_left hw]

theorem keyReturn (h : PublicAPI gi out files product gas) (hw : W.callvalue = 0) :
    KeyInit (callsOf product) gas files.2 W o ↔
      o = ⟨Source.Key.finalState out.out.plan.vk (fresh W Bytes.empty),.halt⟩ := by
  rw [h.keyInit,keyOutput,ite_eq_right (not_not.mpr hw)]

theorem keyState (h : PublicAPI gi out files product gas) :
    ∃ x, (∀ y, KeyInit (callsOf product) gas files.2 W y ↔ y = x) ∧
      x.outcome = .halt ∧ x.worldUnchanged (fresh W Bytes.empty) ∧ x.state.logs = [] ∧
      x.state.halted = some (if W.callvalue ≠ 0 then (.revert,[])
        else (.ret,out.out.plan.vk.runtimeBytes.data.toList)) :=
  ⟨_,fun _ => h.keyInit,Interface.key_output _ _⟩

theorem keyRun (h : PublicAPI gi out files product gas) {code : List UInt8} :
    Constructor.KeyRun (callsOf product) gas files.2 W code ↔
    W.callvalue = 0 ∧ code = out.out.plan.vk.runtimeBytes.data.toList := by
  constructor
  · rintro ⟨hw,t,hr,he⟩
    have ht := (h.key.mp hr).2.2
    rw [he] at ht
    exact ⟨hw,(Prod.mk.inj (Option.some.inj ht)).2⟩
  · rintro ⟨hw,rfl⟩
    exact ⟨hw,_,Source.Key.runs h.keyChecked _,Source.Key.deposited _ _⟩

theorem sourceKeyBytes (h : PublicAPI gi out files product gas) {code : List UInt8}
    (run : Constructor.KeyRun (callsOf product) gas files.2 W code) :
    code = 254 :: Source.Key.bytes (Source.Key.words out.out.plan.vk) ∧
    code.length = out.out.plan.vk.runtimeLen ∧ code.length < 2^200 := by
  rw [(h.keyRun.mp run).2,LoweringV3.VkWindow.runtimeBytes_length,
    Nat.add_comm out.out.plan.vk.len 1]
  exact ⟨Source.Key.image _,rfl,(Source.Key.checked h.keyChecked).1⟩

theorem keyBytes (h : PublicAPI gi out files product gas) {code : List UInt8}
    (hd : Source.Key.deploymentCheck files.2 out.out.plan.vk = true)
    (run : Constructor.KeyRun (callsOf product) gas files.2 W code) :
    code = 254 :: Source.Key.bytes (Source.Key.words out.out.plan.vk) ∧
    code.length = out.out.plan.vk.runtimeLen ∧ code.length ≤ 24576 := by
  obtain ⟨image,len,_⟩ := h.sourceKeyBytes run
  exact ⟨image,len,len.symm ▸ (Source.Key.deployment_checked hd).1⟩

#assert_axioms Interface.key_world [propext] native []
#assert_axioms Interface.key_output [propext, Classical.choice, Quot.sound] native []
#assert_axioms Interface.key_transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyInit [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyState [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyPaid [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyRun [propext, Classical.choice, Quot.sound] native []
#assert_axioms sourceKeyBytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms keyBytes [propext, Classical.choice, Quot.sound] native []

end PublicAPI

end Midfall.CheckedGenerator.Solidity

