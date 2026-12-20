import Midfall.Compiler.Decider.Prefix

/-! The ABI block runs with no locals. The second block starts with
the Solidity immutable addresses, checks the free-memory pointer,
passes all function declarations and initializes the modulus and flag. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV2
open Midfall.LoweringV3 (pfxTail)
open Midfall.LoweringW (LeanAcceptsAcc)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open YulSemantics (Step EvalExpr FunEnv VEnv ExecStmt ExecStmts Stmt Outcome)
open YulSemantics.EVM
open Direct (word)
open Solidity (Deployed copied HasFail reject matchesSize Eligible)
open Accumulator (KeyFacts keyBlock matchesKey)
open Source (Table Body)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}
  {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {helpers : Body} {s t : EvmState} {addr : U256} {qe : Option U256} {cd : Bytes}

variable (f : FunEnv (Dialect c gas))

theorem abi_open (h : pfxAbiWord s.env.calldata R.pv.proofLayout.proofEnd = 0) :
    ExecStmts (Dialect c gas) f [] s (abi R) [] s .normal :=
  Sequence.cons (Step.ifFalse (pfxAbiEv _).ev h)

theorem abi_fail (h : pfxAbiWord s.env.calldata R.pv.proofLayout.proofEnd ≠ 0) :
    ExecStmts (Dialect c gas) f [] s (abi R) [] (reject s 0x1b99e37c) .halt :=
  Sequence.cons (Step.ifTrue (pfxAbiEv _).ev h (Solidity.error_body _ _ _ _))

theorem helpers_run (hd : definitions helpers = true) (V : VEnv (Dialect c gas)) (s : EvmState) :
    ExecStmts (Dialect c gas) f V s helpers V s .normal := by
  apply execStmts_of_funDefs
  intro stmt hs
  have he := List.all_eq_true.mp hd stmt hs
  cases stmt <;> try contradiction
  exact ⟨_,_,_,_,rfl⟩

theorem live_run (addr : U256) (qe : Option U256) (s : EvmState) :
    ExecStmts (Dialect c gas) f (locals addr qe) s pfxTail (live addr qe) s .normal := by
  refine Step.seqCons (Step.letVal (Direct.number_eval _ _ _ frModulusConstant) rfl) ?_
  exact Step.seqCons (Step.letVal (vars := ["success"]) Step.lit rfl) Step.seqNil

theorem low_mem (h : KeyFacts R extra)
    (hm : (loadWord s.memory 64).toNat ≤ R.pv.memory.transcriptMptr)
    (addr : U256) (qe : Option U256) :
    ExecStmts (Dialect c gas) f (locals addr qe) s (memoryGuard R)
      (locals addr qe) (touchMemory s 64 32) .normal := by
  have he := (pfxMemWord_eq_zero s.memory _ h.params.2.2.2.2.2.2.2).mpr hm
  exact Sequence.cons (Step.ifFalse (pfxMemEv _).ev he)

theorem high_mem (h : KeyFacts R extra)
    (hm : R.pv.memory.transcriptMptr < (loadWord s.memory 64).toNat)
    (addr : U256) (qe : Option U256) (helpers : Body) :
    ExecStmts (Dialect c gas) f (locals addr qe) s (preload R helpers)
      (locals addr qe) (reject (touchMemory s 64 32) 0xc9888d23) .halt := by
  have he := mt (pfxMemWord_eq_zero s.memory _ h.params.2.2.2.2.2.2.2).mp hm.not_ge
  exact Step.seqStop (Step.ifTrue (pfxMemEv _).ev he (Solidity.error_body _ _ _ _)) (by decide)

theorem reach_points (hd : definitions helpers = true) (h : KeyFacts R extra)
    (hm : (loadWord s.memory 64).toNat ≤ R.pv.memory.transcriptMptr)
    (addr : U256) (qe : Option U256) :
    ExecStmts (Dialect c gas) f (locals addr qe) s (memoryGuard R ++ helpers ++ pfxTail)
      (live addr qe) (touchMemory s 64 32) .normal :=
  Sequence.append (Sequence.append (low_mem f h hm addr qe) (helpers_run _ hd _ _))
    (live_run _ _ _ _)

#assert_axioms abi_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms abi_fail [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms live_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms low_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms high_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms reach_points [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

