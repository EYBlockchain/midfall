import Midfall.Compiler.Coverage.Vm.Room
import Midfall.Compiler.Coverage.Flow.Table
import Midfall.Compiler.Coverage.SyntaxQvm

/-! Exact source substitution interface for every dynamic QVM address used by arithmetic code. -/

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

structure Constants (l : Vm.Plan) (table : Source.Table) : Prop where
  locals : Flow.Upper table
  y : table.lookup "Y_MPTR" = some (ySlot l)
  selector : table.lookup "SELECTOR_ACC_MPTR" = some l.memory.selectorAccMptr
  theta : table.lookup "THETA_MPTR" = some (pn l.memory.thetaMptr)
  publicInput : table.lookup "INSTANCE_EVAL_MPTR" = some (pn l.memory.instanceEvalMptr)
  result : table.lookup "QUOTIENT_EVAL_MPTR" = some (resultSlot l)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
theorem Constants.of_expected {pv : PlanView} {model : Model}
    (hm : pv.memory = l.memory)
    (hc : constTableOf model = LoweringV3.expectedConsts pv model) :
    Constants l (constTableOf model) := by
  rw [hc]
  refine ⟨Flow.upper_expected ..,?_,?_,?_,?_,?_⟩
  all_goals rw [Flow.lookup_shared (by decide +kernel)]
  · exact (show (Flow.shared pv model).lookup "Y_MPTR" = some (pn pv.memory.yMptr)
      from rfl).trans (by rw [hm]; rfl)
  · exact (show (Flow.shared pv model).lookup "SELECTOR_ACC_MPTR" = some pv.memory.selectorAccMptr
      from rfl).trans (by rw [hm])
  · exact (show (Flow.shared pv model).lookup "THETA_MPTR" = some (pn pv.memory.thetaMptr)
      from rfl).trans (by rw [hm])
  · exact (show (Flow.shared pv model).lookup "INSTANCE_EVAL_MPTR" = some (pn pv.memory.instanceEvalMptr)
      from rfl).trans (by rw [hm])
  · exact (show (Flow.shared pv model).lookup "QUOTIENT_EVAL_MPTR" = some (pn pv.memory.quotientEvalMptr)
      from rfl).trans (by rw [hm]; rfl)

theorem Constants.prime (h : Constants l table) : table.lookup "r" = none :=
  h.locals.none rfl

theorem Constants.local (h : Constants l table) (hi : Flow.lower i = true) (n : Nat) :
    inExpr n (.var i) table sh = .var i := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [inExpr]
    cases shadowed sh i
    · rw [h.locals.none hi]
    · rfl

#assert_axioms Constants.of_expected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Constants.prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Constants.local [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

