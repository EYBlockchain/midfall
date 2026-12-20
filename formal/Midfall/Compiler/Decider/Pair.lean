import Midfall.Compiler.Decider.Runtime
import Midfall.Compiler.Decider.DeployPair

/-! The two-address semantics on an earlier checked pair matches the original named-Yul execution. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs)
open YulSemantics.EVM
open Solidity (fresh Exact Yes No)

variable {files : Scope.Files} {C : Solidity.Context}
  {product : PairingProduct} {c : ExternalCalls} {gas : ExternalGas}
  {cd : Bytes} {o : Obs}

def Context.ofPair (C : Solidity.Context) : Context :=
  ⟨C.world,C.authorized,none⟩

theorem invoke_pair (v : Source.Verifier) :
    invoke c gas none v (Context.ofPair C) cd o ↔ Scope.Lookup.invoke c gas v C cd o := by
  unfold invoke Scope.Lookup.invoke
  simp only [Context.ofPair,dispatch]
  cases Solidity.dispatch C.world.callvalue cd <;> try rfl
  simp

/-- Equality of operational relations includes getters, rejected selectors,
nonzero call values and arbitrary proof calls. -/
theorem pair_runs (h : Scope.Checked files) :
    Run product gas (.pair files.1 files.2) (Context.ofPair C) =
    Scope.Lookup.Run (callsOf product) gas files.1 C := by
  obtain ⟨v,hp,H⟩ := Shell.checked_old h
  funext cd o
  apply propext
  simp only [Run,Files.verifier,H.detected,H.parsed,Scope.Lookup.Run,hp,
    Option.some.injEq,exists_eq_left']
  exact invoke_pair v

theorem pair_solidity (h : Scope.Checked files) :
    Run product gas (.pair files.1 files.2) (Context.ofPair C) =
    Solidity.Run (callsOf product) gas files.1 C := by
  rw [pair_runs h,h.calls]

theorem pair_accepts (h : Scope.Checked files) :
    Accepts product gas (.pair files.1 files.2) (Context.ofPair C) =
    Solidity.SourceYes (callsOf product) gas files.1 C := by
  funext cd
  rw [Accepts,Solidity.SourceYes,pair_solidity h]
  rfl

#assert_axioms invoke_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_solidity [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_accepts [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

