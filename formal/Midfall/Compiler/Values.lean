import Midfall.Compiler.Quotient

/-! Quotient data consumed by multipoint opening. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {fuel : Nat}

open Vm.Execution (resultSlot selectorSlot)
open Direct.Structured (folded)

/-- The PCS reads these four outputs. Scratch values and return data differ
between the two placements of QVM, so they do not enter this interface. -/
structure QuotientValues (o : CertOut) (t : EvmState) (alg : LinearRead G₁)
    (y : FrR) (es : Direct.Terms r) : Prop where
  scalar : heap t (resultSlot o.out.plan) = frWord (-folded es y none)
  coefficient : ∀ k ∈ o.out.plan.sortedSimple,
    heap t (selectorSlot o.out.plan k) = frWord (folded es y (some k))
  split : heap t (Source.quotientSlot o) = frWord alg.splittingFactor
  factor : heap t (Source.quotientSlot o + 32) = frWord (1 - alg.xn)

omit [Group G₁] [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
theorem Quotient.values {o : CertOut} {s t : EvmState} {alg : LinearRead G₁}
    {y : FrR} {es : Direct.Terms r} (h : Quotient o s t alg y es) :
    QuotientValues o t alg y es := ⟨h.scalar,h.coefficient,h.split,h.factor⟩

#assert_axioms Quotient.values [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
