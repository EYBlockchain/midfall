import Midfall.Compiler.Scope.Installation
import Midfall.Compiler.Scope.Arity

/-!
Public dispatch, deployment and verification on exactly the original,
named, parsed source pair. The sole size or deployment premise for
dispatch concerns unvalued calls to the verification selector. The
certificate applies regardless of the selected arithmetic lowering.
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

namespace SourceAPI

open Lookup (Run Initialized Deployment)
open Solidity (buildSelector authorizedSelector Bounds)
open Solidity.Interface (Verifying Unknown)

theorem paid (h : SourceAPI gi out files product gas) (hw : C.world.callvalue ≠ 0) :
    Run (callsOf product) gas files.1 C cd o ↔ o = invalid (fresh C.world cd) := by
  rw [h.scope.calls]
  exact h.lowered.paid hw

theorem unknown (h : SourceAPI gi out files product gas) (hs : Unknown cd) :
    Run (callsOf product) gas files.1 C cd o ↔ o = invalid (fresh C.world cd) := by
  rw [h.scope.calls]
  exact h.lowered.unknown hs

theorem short (h : SourceAPI gi out files product gas) (hs : cd.size < 4) :
    Run (callsOf product) gas files.1 C cd o ↔ o = invalid (fresh C.world cd) :=
  h.unknown (Solidity.Interface.short_unknown hs)

theorem malformed (h : SourceAPI gi out files product gas)
    (hs : bytesTake cd 0 4 = some fnSigVerifyProof) (hb : ¬ Bounds cd) :
    Run (callsOf product) gas files.1 C cd o ↔ o = invalid (fresh C.world cd) := by
  rw [h.scope.calls]
  exact h.lowered.malformed hs hb

theorem getters (h : SourceAPI gi out files product gas) (hw : C.world.callvalue = 0) :
    (bytesTake cd 0 4 = some buildSelector →
      (Run (callsOf product) gas files.1 C cd o ↔
        o = returns (fresh C.world cd) out.out.model.buildId)) ∧
    (bytesTake cd 0 4 = some authorizedSelector →
      (Run (callsOf product) gas files.1 C cd o ↔
        o = returns (fresh C.world cd) C.authorized)) := by
  rw [h.scope.calls]
  exact h.lowered.getters hw

theorem build (h : SourceAPI gi out files product gas) (hw : C.world.callvalue = 0) :
    Run (callsOf product) gas files.1 C (buildSelector ++ suffix) o ↔
      o = returns (fresh C.world (buildSelector ++ suffix)) out.out.model.buildId := by
  rw [h.scope.calls]
  exact h.lowered.build hw

theorem authorized (h : SourceAPI gi out files product gas) (hw : C.world.callvalue = 0) :
    Run (callsOf product) gas files.1 C (authorizedSelector ++ suffix) o ↔
      o = returns (fresh C.world (authorizedSelector ++ suffix)) C.authorized := by
  rw [h.scope.calls]
  exact h.lowered.authorized hw

theorem dispatch (h : SourceAPI gi out files product gas)
    (hv : Verifying C cd → C.Matches out ∧ cd.size < 2^36) :
    CallResult out C cd (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) := by
  rw [h.scope.calls]
  exact h.lowered.dispatch hv

theorem calls (h : SourceAPI gi out files product gas) (hC : C.Matches out) (hs : cd.size < 2^36) :
    CallResult out C cd (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) :=
  h.dispatch fun _ => ⟨hC,hs⟩

theorem total (h : SourceAPI gi out files product gas) (hC : C.Matches out) (hs : cd.size < 2^36) :
    Terminal C cd (Run (callsOf product) gas files.1 C cd) :=
  (h.calls hC hs).terminal

theorem terminates (h : SourceAPI gi out files product gas)
    (hv : Solidity.dispatch C.world.callvalue cd = .verify → C.Matches out ∧ cd.size < 2^36) :
    Terminal C cd (Run (callsOf product) gas files.1 C cd) := by
  rw [h.scope.calls]
  exact h.lowered.terminates hv

theorem runtimeAfter (h : SourceAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C) (hm : Runtime.Method cd) :
    Exact (fresh C.world cd) (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) :=
  h.runtime hm (h.initialized hi).value (h.initialized hi).key

theorem gettersAfter (h : SourceAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C) :
    (bytesTake cd 0 4 = some buildSelector →
      (Run (callsOf product) gas files.1 C cd o ↔ o = returns (fresh C.world cd) bid)) ∧
    (bytesTake cd 0 4 = some authorizedSelector →
      (Run (callsOf product) gas files.1 C cd o ↔ o = returns (fresh C.world cd) addr)) := by
  rw [h.scope.calls]
  exact h.lowered.gettersAfter ((Initialized.iff h.scope).mp hi)

theorem callsAfter (h : SourceAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C) (hs : cd.size < 2^36) :
    CallResult out C cd (Run (callsOf product) gas files.1 C cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) :=
  h.calls (h.initialized hi).key hs

theorem anyValue (h : SourceAPI gi out files product gas)
    (hi : Initialized files product gas W addr args bid C) (value : U256) (hs : cd.size < 2^36) :
    CallResult out (C.withValue value) cd
      (Run (callsOf product) gas files.1 (C.withValue value) cd)
      (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd) :=
  h.calls ((h.initialized hi).key.withValue value) hs

theorem execute (h : SourceAPI gi out files product gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃ C, Deployment gi out files product gas W addr (wordToBytesBE addr)
        out.out.model.buildId C ∧
      (∀ cd, cd.size < 2^36 → CallResult out C cd
        (Run (callsOf product) gas files.1 C cd)
        (LoweringV2.LeanAccepts (renderOf gi out) keccak256 cd)) ∧
      (∀ cd value, value ≠ 0 → ∀ o,
        Run (callsOf product) gas files.1 (C.withValue value) cd o ↔
          o = invalid (fresh (C.withValue value).world cd)) := by
  have d := h.deploy hw ha
  exact ⟨_,d,fun _ hs => h.calls d.key hs,fun _ _ hv _ => h.paid hv⟩

#assert_axioms paid [propext, Classical.choice, Quot.sound] native []
#assert_axioms unknown [propext, Classical.choice, Quot.sound] native []
#assert_axioms short [propext, Classical.choice, Quot.sound] native []
#assert_axioms malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms getters [propext, Classical.choice, Quot.sound] native []
#assert_axioms build [propext, Classical.choice, Quot.sound] native []
#assert_axioms authorized [propext, Classical.choice, Quot.sound] native []
#assert_axioms dispatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms total [propext, Classical.choice, Quot.sound] native []
#assert_axioms terminates [propext, Classical.choice, Quot.sound] native []
#assert_axioms runtimeAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms gettersAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms callsAfter [propext, Classical.choice, Quot.sound] native []
#assert_axioms anyValue [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute [propext, Classical.choice, Quot.sound] native []

end SourceAPI

end Midfall.CheckedGenerator.Scope

