import Midfall.Compiler.Coverage.SyntaxRoutines

/-! The helper lookup tests also cover scalar inversion, batch inversion, final pairing and accumulator validation. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Envelope
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Source (Body Table Verifier)
open Direct (num)
open YulSemantics.EVM
open Backend
variable {ctx : PartialCtx} {p : Shell.Pin} {m : Model}

open Backend.Lex (Chars)
open Source (Toks)
open Scope.Grammar (body braces)


open Envelope (light)
open GenAst

open Direct.Structured (Output guardBody guardText)
open Typing (preflight protect lag helpersAt startup verifierTail)
variable {pv : PlanView} {q : Body} {o : Output} {repaired : Bool} {qs : String}

open Typing (Supply common carried Numerator)
open Solidity (viewOf)
open YulSemantics (Stmt)
variable {cs : Table}

open Solidity (Bundle)
variable {B : Bundle} {v : Variant} {d : Direct.Build} {b : Body}

open Inline (inlineContractConstants)
open Solidity (DisjointNames disjoint_append)
open Midfall.LoweringV3 (pfxTail)
variable {R : Render r G₁ G₂ Gₜ} {w : Verifier} {xs : Table}
omit [DecidableEq G₂]

open YulSemantics (lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)
open Midfall.LoweringV3.BatchInvert (biSingleArm)
open Midfall.LoweringV3.TranscriptRows
open Decider.Routine (Template)
local notation "F" => Solidity.top ExternalCalls.none ExternalGas.any
variable {name : String} {x : Template} {s : Body} {fuel : Nat}

open Midfall.LoweringV2.Blocks
open Midfall.LoweringV3.BatchInvert (helperBody)
open Weights.Batch (gasExpr)

theorem inverse_checks (a : Solidity.Parameters R.pv R.model xs)
    (hu : Opening.scratch R.plan + 192 < 2^256) (s : Body) :
    Routine.inverseCheck (Opening.scratch R.plan) R.model.templateConstants.gas.modexp
      (book R ++ s) = true := by
  have hr : R.consts.lookup "FR_MODULUS" = some r :=
    a.lookup (LoweringV3.expectedConsts_lookups R.pv R.model).1
  rw [Routine.inverseCheck,decide_eq_true hu,Bool.true_and]
  apply routine
  rw [← Compare.declaration_eq a hr]
  kernel_rfl

theorem batch_checks (a : Solidity.Parameters R.pv R.model xs) (s : Body) :
    Routine.batchCheck (biSingleArm R.consts) R.model.templateConstants.gas.modexp
      (book R ++ s) = true := by
  have hg : R.consts.lookup "MODEXP_GAS" = some R.model.templateConstants.gas.modexp :=
    a.lookup (Compare.sites R.pv R.model).1
  let fs := F (book R ++ s)
  have he : lookupFun fs "batch_invert" = some
      (⟨["success","mptr_start","mptr_end","scratch_mptr","r"],["ret","precompile_failed"],
        helperBody R.consts emitBatchInvertAt⟩,fs) := by kernel_rfl
  rw [Weights.Batch.emitted,gasExpr,hg] at he
  exact routine he

theorem final_checks (h : Final.Pinned (Final.layout R.plan) R.consts) (s : Body) :
    Routine.finalCheck R.plan (book R ++ s) = true := by
  rw [Routine.finalCheck,← Final.helper_eq (R := R) h]
  exact routine (by kernel_rfl)

theorem last_pinned (h : Last gi B) :
    Final.Pinned (Final.layout B.base.output.out.plan) (renderOf gi B.base.output).consts := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · exact ((Final.check_iff _).mp h).2
  · exact h.batch.pin

theorem book_clear (R : Render r G₁ G₂ Gₜ) : Accumulator.clear (book R) = true := by
  kernel_rfl

theorem carry_checks (R : Render r G₁ G₂ Gₜ) {i : Nat}
    (h : Accumulator.Checked R.plan i R.consts) (s : Body) :
    Routine.carryCheck R.plan i (book R ++
      (inlineContractConstants R.consts (Accumulator.rawHelpers R.plan i) ++ s)) = true := by
  have ht := Accumulator.checked_helpers (c := ExternalCalls.none) (gas := ExternalGas.any)
    h (book_clear R) s
  simp only [Routine.carryCheck,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨routine ht.shift,routine ht.sentinel⟩,routine ht.packing⟩,routine ht.coord⟩,
    routine ht.point⟩,routine ht.validate⟩

#assert_axioms inverse_checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms batch_checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms final_checks [propext, Classical.choice, Quot.sound] native []
#assert_axioms last_pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms book_clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms carry_checks [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
