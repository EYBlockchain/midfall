import Midfall.Compiler.Decider.Pair
import Midfall.Compiler.Decider.Plain
import Midfall.Compiler.Public.Semantics

/-! Recover the original public pair theorem from the accumulator-aware pipeline. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs)
open YulSemantics.EVM
open Solidity (fresh Exact Yes No)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {job : Build}
  {product : PairingProduct} {gas : ExternalGas}
  {cd π : Bytes} {u : Array (Fr r)}

variable {files : Scope.Files} {C : Solidity.Context}

theorem Execution.equivalent (h : Execution gi job product gas (Context.ofPair C))
    (ha : gi.cfg.accumulator = none) (hf : job.files = .pair files.1 files.2)
    (scope : Scope.Checked files) :
    Release.Equivalent gi ⟨job.bundle,files⟩ product gas C := by
  have q := h.plain ha
  have byProof : ∀ π u cd, job.encode gi π u = .ok cd →
      (Solidity.Native gi π u ↔ Accepts product gas job.files (Context.ofPair C) cd) :=
    fun _ _ _ he => q.accepts_encoded he
  obtain ⟨_,verifier,decoded,native,caller,_,failed⟩ := q
  rw [hf,pair_solidity scope] at verifier
  rw [hf,pair_accepts scope] at decoded native caller byProof
  exact ⟨verifier,decoded,native,caller,byProof,failed⟩

theorem generated_pair [DecidableEq G₂] {fuel : Nat} {t : Target}
    (h : generate fuel gi t = some job) (ha : gi.cfg.accumulator = none)
    (hf : job.files = .pair files.1 files.2) (scope : Scope.Checked files)
    (laws : Release.BackendLaws gi product gas)
    (hw : C.world.callvalue = 0) (hc : C.Matches job.out) :
    Release.Equivalent gi ⟨job.bundle,files⟩ product gas C := by
  obtain ⟨_,builtJob⟩ := built h
  have hp := builtJob.parsed.1
  rw [hf,Files.verifier,Shell.detect_old scope] at hp
  have hi : Installed job.out t.pin (Context.ofPair C) := by
    rw [← hp]
    refine ⟨hc,trivial,?_,?_⟩ <;> intro q he <;> cases he
  have hg : CanSample t.pin gas := by
    rw [← hp]
    exact fun he => by cases he
  exact (builtJob.execute laws hg hi hw).equivalent ha hf scope

#assert_axioms Execution.equivalent [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated_pair [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

