import Midfall.Compiler.Constructor.Profile

/-!
Run the constructor profile check on the entire emitted verifier.
The parser is shared with the runtime certificate.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]


def validate (gi : GenInput r G₁ G₂ Gₜ) (src : Bytes) : Bool :=
  match Source.verifier src with
  | none => false
  | some v => check gi v

theorem validated {gi : GenInput r G₁ G₂ Gₜ} {src : Bytes}
    (ok : validate gi src = true) :
    ∃ v, Source.verifier src = some v ∧ check gi v = true := by
  unfold validate at ok
  split at ok
  · cases ok
  · exact ⟨_,by assumption,ok⟩

theorem validate_iff {gi : GenInput r G₁ G₂ Gₜ} {src : Bytes} {v : Verifier}
    (h : Source.verifier src = some v) :
    validate gi src = true ↔ check gi v = true := by
  rw [validate,h]

#assert_axioms validated [propext, Classical.choice, Quot.sound] native []
#assert_axioms validate_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
