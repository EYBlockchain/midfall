import Midfall.Compiler.Backend.Templates
import Midfall.Compiler.Backend.ExampleSmoke

/-!
Evaluation of the concrete quotient interpreter template.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance qcharsModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance qcharsModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


open Lean Meta Elab Tactic

private def program : QuotientProgram :=
  { len := 0
    opUsage := quotientVmOpcodeUsageDefault
    memUsage := quotientVmMemUsageDefault
    constMptr := 7968
    evalNumerMptr := 15648
    traceIdMptr := 15680
    selectorPowerMptr := 15712
    selectorMaxPower := 0
    selectorTailUpdates := []
    stackMptr := 15712
    programMptr := 7968
    guards := ⟨0,1,15872⟩ }

open QuotientFold

def actualBlocks : QuotientComputationBlocks :=
  ⟨qCtx.quotientInlineComputations,qCtx.quotientEvalNumerComputations,
    qCtx.quotientPostVmComputations,qCtx.quotientNativePermutationComputation,
    qCtx.quotientNativeLookupComputation,qCtx.quotientNativeIdentityComputations⟩


/- The rows are data only. The kernel equality chosen_eq checks every line
against the original computations in the model. -/
local syntax "candidateLines%" : term
local elab_rules : term
  | `(candidateLines%) => do
    let chars (xs : List (List String)) := xs.map (List.map String.toList)
    return toExpr (chars qCtx.quotientInlineComputations,chars qCtx.quotientPostVmComputations)

def rawLines : List (List Lex.Chars) × List (List Lex.Chars) := candidateLines%

def chosen (flags : QuotientHelperFlags) : PartialCtx :=
  { Text.releaseCtx qCtx with
    quotientDirect := none
    quotientProgram := some program
    quotientInlineComputations := rawLines.1.map (List.map String.ofList)
    quotientPostVmComputations := rawLines.2.map (List.map String.ofList)
    quotientPow5Helper := flags.pow5
    quotientLimb7Helper := flags.limb7
    quotientWideLimb7Helper := flags.wideLimb7
    simpleSelectorCols := [0] }

theorem chosen_eq : chosen actualBlocks.helperFlags = qCtx := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

def scanFlags : {f // QuotientComputationBlocks.helperFlags = f} :=
  ⟨_,by
    delta QuotientComputationBlocks.helperFlags QuotientComputationBlocks.anyLineContains
      blockContains
    simp only [Lex.contains_eq,Text.literalChars]
    rfl⟩

theorem flags_off : actualBlocks.helperFlags = ⟨false,false,false⟩ := by
  rw [scanFlags.property]
  have h : let f := scanFlags.val actualBlocks
           f.pow5 = false ∧ f.limb7 = false ∧ f.wideLimb7 = false := by decide +kernel
  cases e : scanFlags.val actualBlocks with
  | mk p l w =>
    rw [e] at h
    simp only at h
    rw [h.1,h.2.1,h.2.2]

def codeCtx : PartialCtx := chosen ⟨false,false,false⟩

theorem code_eq : codeCtx = qCtx := by rw [codeCtx,←flags_off,chosen_eq]

open Text

set_option maxHeartbeats 6500000

def prefixChars : {cs : Lex.Chars // (renderQuotientHelpers codeCtx).toList = cs} :=
  ⟨_,by
    delta renderQuotientHelpers codeCtx chosen
    simp only [Bool.false_eq_true,ite_false,String.toList_append,literalChars]
    rfl⟩

def programChars : {cs : Lex.Chars // (renderQuotientNumeratorBlock codeCtx).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderQuotientNumeratorBlock codeCtx chosen Text.releaseCtx program
      quotientVmOpcodeUsageDefault quotientVmMemUsageDefault
    simp only [Bool.false_eq_true,ite_false,Bool.false_and,Bool.false_or,
      List.length_cons,List.length_nil,lt_self_iff_false,Nat.zero_lt_succ,ite_true]
    simp only [extend_append]
    simp only [extend,jinja_chars,String.toList_append,hex_eq,literalChars]
    simp only [List.zipIdx_map,List.flatMap_map,Prod.map_fst,String.toList_ofList]
    rfl⟩

#assert_axioms code_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms programChars [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
