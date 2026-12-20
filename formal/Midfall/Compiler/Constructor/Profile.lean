import Midfall.Compiler.Constructor.Program

/-!
Validation of the inlined, parsed constructor assembly. Only the wide MSM
scratch offset and frame length are recovered from the program. Compare
the entire AST and check the deployed codecs on all fixed probe points.
No precompile decision is supplied as a premise.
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

def zeros (n : Nat) := bytesOfWords (List.replicate n 0)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

def Aligned (gi : GenInput r G₁ G₂ Gₜ) : Prop :=
  gi.E.g1.toEip 1 = zeros 4 ∧
  gi.E.g1.toEip P.g₁ = bytesOfWords katG1GenWords ∧
  gi.E.g1.toEip P.g₁⁻¹ = bytesOfWords katG1NegWords ∧
  gi.E.g1.toEip (P.g₁ * P.g₁) = bytesOfWords katG1DoubleWords ∧
  gi.encG2 1 = zeros 8 ∧
  gi.encG2 P.g₂ = bytesOfWords katG2GenWords

instance (gi : GenInput r G₁ G₂ Gₜ) : Decidable (Aligned gi) := by
  unfold Aligned
  infer_instance

def check (gi : GenInput r G₁ G₂ Gₜ) (v : Verifier) : Bool :=
  let b := v.smoke
  match recover b with
  | none => false
  | some l => decide (l.Fits ∧ Aligned gi) && YulSemantics.SyntaxEq.stmtsBeq b (program l)

theorem checked {gi : GenInput r G₁ G₂ Gₜ} {v : Verifier} (ok : check gi v = true) :
    ∃ l, l.Fits ∧ Aligned gi ∧ v.smoke = program l := by
  dsimp only [check] at ok
  split at ok
  · cases ok
  · obtain ⟨h,eq⟩ := (Bool.and_eq_true _ _).mp ok
    obtain ⟨hf,ha⟩ := of_decide_eq_true h
    exact ⟨_,hf,ha,YulSemantics.SyntaxEq.stmtsBeq_eq _ _ eq⟩

#assert_axioms checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
