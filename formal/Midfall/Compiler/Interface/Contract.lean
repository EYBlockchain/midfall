import Midfall.Compiler.Interface.Dispatch
import Midfall.Compiler.Parity.Transfer

/-!
An observational certificate for a pair of source files. It mentions
neither a particular compiler run nor its proof witnesses. The runtime
relation and both constructor relations operate on the supplied files.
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

structure PublicAPI (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) (files : Parity.Files)
    (product : PairingProduct) (gas : ExternalGas) : Prop where
  parsed : ∃ v, Source.verifier files.1 = some v ∧ Source.pins out v
  checked : Constructor.validate gi files.1 = true
  keyChecked : Source.Key.check files.2 out.out.plan.vk = true
  key : ∀ {s t : EvmState} {exit : YulSemantics.Outcome},
    Source.Key.Runs (callsOf product) gas files.2 s exit t ↔
      exit = .halt ∧ t = Source.Key.finalState out.out.plan.vk s ∧
      t.halted = some (.ret,out.out.plan.vk.runtimeBytes.data.toList)
  raw : ∀ {W : ExecEnv} {args : Bytes} {res : Constructor.Result},
    Constructor.Run (callsOf product) gas files.1 W args res ↔
    Constructor.evaluate files.1 W args = some res
  runtime : ∀ {cd : Bytes} {C : Context},
    Runtime.Method cd → C.world.callvalue = 0 → C.Matches out →
    Exact (fresh C.world cd) (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd)

theorem PublicAPI.transfer (h : PublicAPI gi out files product gas)
    (same : Parity.SameFiles files other) :
    PublicAPI gi out other product gas := by
  obtain ⟨v,hv,hp⟩ := h.parsed
  refine ⟨⟨v,same.verifier.parsed.symm.trans hv,hp⟩,
    (same.validate gi).symm.trans h.checked,
    (same.key_check _).symm.trans h.keyChecked,?_,?_,?_⟩
  · intro s t exit
    exact same.key_runs.symm.trans h.key
  · intro W args res
    rw [← same.constructor_run,← same.evaluate]
    exact h.raw
  · intro cd C hm hw hC
    rw [← same.calls]
    exact h.runtime hm hw hC

theorem PublicAPI.iff (same : Parity.SameFiles files other) :
    PublicAPI gi out files product gas ↔ PublicAPI gi out other product gas :=
  ⟨fun h => h.transfer same,fun h => h.transfer same.symm⟩

#assert_axioms PublicAPI.transfer [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicAPI.iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity

