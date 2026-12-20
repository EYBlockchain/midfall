import Midfall.Compiler.Decider.Execution

/-! All placements reduce to the original unbatched verifier when no accumulator is configured. -/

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

variable {C : Context}

theorem native_plain (ha : gi.cfg.accumulator = none) (π : Bytes) (u : Array (Fr r)) :
    Native gi π u ↔ Solidity.Native gi π u := by
  rw [Native,plain ha]
  rfl

theorem raw_plain (ha : gi.cfg.accumulator = none) (out : CertOut) (cd : Bytes) :
    Raw gi out cd ↔ LeanAccepts (renderOf gi out) keccak256 cd :=
  leanAcceptsAcc_iff_noAcc (renderOf gi out) ha keccak256 cd

/-- The same scope as Execution, now stated entirely with verifyNative
and the earlier strict ABI predicate. This includes externally deployed
quotients and all accumulator-free inline choices. -/
structure PlainExecution (gi : GenInput r G₁ G₂ Gₜ) (job : Build)
    (product : PairingProduct) (gas : ExternalGas) (C : Context) : Prop where
  calls : ∀ cd (value : U256), cd.size < 2^36 →
    CallResult job.out job.variant.pin (C.withValue value) cd
      (Run product gas job.files (C.withValue value) cd)
      (LeanAccepts (job.render gi) keccak256 cd)
  verifier : ∀ cd, Runtime.Method cd →
    Exact (fresh C.world cd) (Run product gas job.files C cd)
      (LeanAccepts (job.render gi) keccak256 cd)
  decoded : ∀ cd, Accepts product gas job.files C cd ↔
    LeanAccepts (job.render gi) keccak256 cd
  native : ∀ π u, u.size = gi.cfg.numInstances →
    (Solidity.Native gi π u ↔ ∃ cd, job.encode gi π u = .ok cd ∧
      Accepts product gas job.files C cd)
  caller : ∀ cd, Accepts product gas job.files C cd ↔
    ∃ π u, u.size = gi.cfg.numInstances ∧ job.encode gi π u = .ok cd ∧ Solidity.Native gi π u
  encoded : ∀ π u cd, job.encode gi π u = .ok cd →
    Exact (fresh C.world cd) (Run product gas job.files C cd) (Solidity.Native gi π u)
  failed : ∀ π u e, u.size = gi.cfg.numInstances → job.encode gi π u = .error e →
    ¬ Solidity.Native gi π u

theorem Execution.plain (h : Execution gi job product gas C) (ha : gi.cfg.accumulator = none) :
    PlainExecution gi job product gas C := by
  obtain ⟨calls,verifier,decoded,native,caller,encoded,failed⟩ := h
  simp only [native_plain ha,raw_plain ha] at calls verifier decoded native caller encoded failed
  exact ⟨calls,verifier,decoded,native,caller,encoded,failed⟩

theorem PlainExecution.accepts_encoded (h : PlainExecution gi job product gas C)
    (he : job.encode gi π u = .ok cd) :
    Solidity.Native gi π u ↔ Accepts product gas job.files C cd := by
  rw [h.native π u (Solidity.arity he),he]
  simp

theorem PlainExecution.observe (h : PlainExecution gi job product gas C)
    (he : job.encode gi π u = .ok cd) :
    (∃! o, Run product gas job.files C cd o) ∧
    ∀ o, Run product gas job.files C cd o →
      (Yes (fresh C.world cd) o ↔ Solidity.Native gi π u) ∧
      (No (fresh C.world cd) o ↔ ¬ Solidity.Native gi π u) :=
  let e := h.encoded π u cd he
  ⟨e.unique,fun _ ho => ⟨e.iff _ ho,e.no_iff ho⟩⟩

#assert_axioms native_plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Execution.plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms PlainExecution.accepts_encoded [propext, Classical.choice, Quot.sound] native []
#assert_axioms PlainExecution.observe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

