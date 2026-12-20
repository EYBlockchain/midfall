import Midfall.Compiler.Scope.Lookup
import Midfall.Compiler.Interface.Certificate

/-!
An interface certificate for original, named, parsed source. Its call
and constructor predicates refer to the declaration-lookup semantics,
independently of the compiler's inlining pass and a particular emission
mode. This certificate is equivalent to a grammar and scope certificate
together with the public interface for the inlined source.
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

structure SourceAPI (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) (files : Files)
    (product : PairingProduct) (gas : ExternalGas) : Prop where
  scope : Checked files
  parsed : ∃ v, Source.verifier files.1 = some v ∧ Source.pins out v
  checked : Constructor.validate gi files.1 = true
  keyChecked : Source.Key.check files.2 out.out.plan.vk = true
  key : ∀ {s t : EvmState} {exit : YulSemantics.Outcome},
    Lookup.KeyBody (callsOf product) gas files.2 s exit t ↔
      exit = .halt ∧ t = Source.Key.finalState out.out.plan.vk s ∧
      t.halted = some (.ret,out.out.plan.vk.runtimeBytes.data.toList)
  raw : ∀ {W : ExecEnv} {args : Bytes} {res : Constructor.Result},
    Lookup.ConstructorRun (callsOf product) gas files.1 W args res ↔
    Constructor.evaluate files.1 W args = some res
  runtime : ∀ {cd : Bytes} {C : Context},
    Runtime.Method cd → C.world.callvalue = 0 → C.Matches out →
    Exact (fresh C.world cd) (Lookup.Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd)

theorem Checked.sourceAPI (h : Checked files) (api : PublicAPI gi out files product gas) :
    SourceAPI gi out files product gas := by
  refine ⟨h,api.parsed,api.checked,api.keyChecked,?_,?_,?_⟩
  · intro s t exit
    rw [h.key_body]
    exact api.key
  · intro W args res
    rw [h.constructors]
    exact api.raw
  · intro cd C hm hw hC
    rw [h.calls]
    exact api.runtime hm hw hC

namespace SourceAPI

theorem lowered (h : SourceAPI gi out files product gas) :
    PublicAPI gi out files product gas := by
  refine ⟨h.parsed,h.checked,h.keyChecked,?_,?_,?_⟩
  · intro s t exit
    rw [← h.scope.key_body]
    exact h.key
  · intro W args res
    rw [← h.scope.constructors]
    exact h.raw
  · intro cd C hm hw hC
    rw [← h.scope.calls]
    exact h.runtime hm hw hC

theorem iff :
    SourceAPI gi out files product gas ↔ Checked files ∧ PublicAPI gi out files product gas :=
  ⟨fun h => ⟨h.scope,h.lowered⟩, fun h => h.1.sourceAPI h.2⟩

theorem transfer (h : SourceAPI gi out files product gas) (same : Parity.SameFiles files other) :
    SourceAPI gi out other product gas :=
  (h.scope.transfer same).sourceAPI (h.lowered.transfer same)

#assert_axioms Checked.sourceAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms lowered [propext, Classical.choice, Quot.sound] native []
#assert_axioms iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms transfer [propext, Classical.choice, Quot.sound] native []

end SourceAPI

end Midfall.CheckedGenerator.Scope

