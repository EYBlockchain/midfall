import Midfall.Compiler.Coverage.Vm.RuntimeSelect

/-! Dispatch reaches each requested arithmetic arm of the emitted switch. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Lowering Midfall.Lowering.GenAst Midfall.Lowering.Inline
open Midfall.Generator.PlanNew (pn)
open Midfall.Generator (templateConstantsDefault QuotientVmTemplateConstants)
open Midfall.LoweringV2 (Model constTableOf)
open YulSemantics (Literal)
open YulSemantics.EVM (evm)
open Syntax.Qvm (Replies)
variable {table : Source.Table} {sh : List String} {ctx : PartialCtx}
  {prog : QuotientProgram} {replies : Replies} {block : Source.Body}

open Midfall.Generator Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator
open Syntax.Qvm (arms native respond)


set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

theorem selectPushConst (h : prog.opUsage.pushConst = true) :
    found qOpPushConst (arms ctx prog replies) =
      some (.number qOpPushConst,qArmBodyPushConst ctx prog tc) := by
  rw [found_all,h]
  rfl

theorem selectPushMemToken (h : prog.opUsage.pushMemToken = true) :
    found qOpPushMemToken (arms ctx prog replies) =
      some (.number qOpPushMemToken,qArmBodyPushMemToken ctx prog tc) := by
  rw [found_all,h]
  rfl

theorem selectPushMemTokenOffset (h : prog.opUsage.pushMemTokenOffset = true) :
    found qOpPushMemTokenOffset (arms ctx prog replies) =
      some (.number qOpPushMemTokenOffset,qArmBodyPushMemTokenOffset ctx prog tc) := by
  rw [found_all,h]
  rfl

theorem selectAdd (h : prog.opUsage.add = true) :
    found qOpAdd (arms ctx prog replies) =
      some (.number qOpAdd,qArmBodyAdd ctx prog tc) := by
  rw [found_all,h]
  rfl

theorem selectMul (h : prog.opUsage.mul = true) :
    found qOpMul (arms ctx prog replies) =
      some (.number qOpMul,qArmBodyMul ctx prog tc) := by
  rw [found_all,h]
  rfl

theorem selectNeg (h : prog.opUsage.neg = true) :
    found qOpNeg (arms ctx prog replies) =
      some (.number qOpNeg,qArmBodyNeg ctx prog tc) := by
  rw [found_all,h]
  rfl

theorem selectFoldMain (h : prog.opUsage.foldMain = true) :
    found qOpFoldMain (arms ctx prog replies) =
      some (.number qOpFoldMain,qArmBodyFoldMain ctx prog tc) := by
  rw [found_all,h]
  rfl

theorem selectFoldSelector (h : prog.opUsage.foldSelector = true) :
    found qOpFoldSelector (arms ctx prog replies) =
      some (.number qOpFoldSelector,qArmBodyFoldSelector ctx prog tc) := by
  rw [found_all,h]
  rfl

theorem selectNativePermutation (h : prog.opUsage.nativePermutation = true)
    (hh : 0 < replies.permutation.length) :
    found qOpNativePermutation (arms ctx prog replies) =
      some (.number qOpNativePermutation,respond prog replies.permutation) := by
  rw [found_all,h]
  rw [show decide (_ > 0) = true from decide_eq_true hh]
  rfl

theorem selectNativeLookup (h : prog.opUsage.nativeLookup = true)
    (hh : 0 < replies.lookup.length) :
    found qOpNativeLookup (arms ctx prog replies) =
      some (.number qOpNativeLookup,respond prog replies.lookup) := by
  rw [found_all,h]
  rw [show decide (_ > 0) = true from decide_eq_true hh]
  rfl

#assert_axioms selectPushConst [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectPushMemToken [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectPushMemTokenOffset [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectAdd [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectMul [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectNeg [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectFoldMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectFoldSelector [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectNativePermutation [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectNativeLookup [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

