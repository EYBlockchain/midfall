import Midfall.Compiler.Coverage.Vm.RuntimePower

/-! Complete all prologue branches, including no selectors, unused selectors and selector plans requiring no exponentiation. -/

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

open Midfall.Lowering.GenAst (yop ylit yvar ylet yset yfor yblock yif yexpr qvmLoopPre)
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM (b2w)
open Syntax.Qvm (Replies)
variable {table : Source.Table} {ctx : PartialCtx}
  {prog : QuotientProgram} {replies : Replies}
  {block pre post : Source.Body} {ix j ix' j' : Nat} {vy top top' : Value}
  {op : Vm.Execution.Arithmetic} {ops : List Arithmetic.Op}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {flag flag' : Bool} {ns es : Locals}
  {dep dep' : Nat} {D : Code}

variable {stk stk' : List Formal.Algebra} {A : Nat → Formal.Algebra}
  {ws : Cells} {k₀ : Nat} {op₀ : Arithmetic.Op}

open Qvm.Emit (bytes Octets bytes_append)
open Midfall.Generator.PlanNew (usedHas)
variable {ops' : List Arithmetic.Op}

variable {M M' : Formal.Algebra} {A' : Nat → Formal.Algebra}

open Fold (Bucket validGaps gapFor)
open Midfall.Generator (QuotientIdentity)
variable {terms : List Vm.Term} {ls : List Bucket} {gs : List (Option Nat)}
  {key gap : Nat} {bk : Bucket} {row : Stream} {ids : List QuotientIdentity}

open Midfall.Generator (QuotientProgramItem ConstraintSystemMeta)
open Midfall.Generator.QuotientBlocks (QuotientIdentityParts)
open Qvm.Emit (Placed tree)
open Midfall.CheckedGenerator.Arithmetic (emit values stack fold packet peak)
variable {frame : Vm.Frame} {expr : Direct.Expr FrR} {idn : QuotientIdentity}
  {rows : Direct.Gates} {parts : QuotientIdentityParts}
  {rest : List QuotientProgramItem} {ts : List QuotientIdentity}

open Midfall.CheckedGenerator.Arithmetic (constants)
open Qvm.Trace (regular)
open Midfall.Generator (SelectorFoldPlan)

variable {vk : Key}

theorem fill_size (n : Nat) (p : QuotientProgram) (base r : Expr) :
    (fill n p base r).length ≤ 2 := by
  unfold fill
  split_ifs <;> simp

theorem begin_size (l : Vm.Plan) (p : QuotientProgram) :
    (beginVm l p).length ≤ 11 := by
  unfold beginVm fill
  split_ifs <;> simp [prepare,registers]

theorem fill_runs (h : Board l g B c) (rt : Route l g ids)
    (hs : Seed l xs 0 0) (hy : Represents vy (batch l)) :
    ∃ ys, Core l g ys 0 (fun _ => 0) ∧
      Exec c ⟨base l vy,xs⟩
        (.stmts (fill l.sortedSimple.length g.program
          (ylit l.memory.selectorAccMptr) (yvar "r"))) ⟨base l vy,ys⟩ 870 := by
  rw [fill]
  split
  · obtain ⟨ws,hw,he⟩ := clear_runs h vy hs
    split
    · obtain ⟨ys,hy,hr⟩ := power_runs h hw hy
      exact ⟨ys,hy,(he.cons hr.single).mono (by decide)⟩
    · rename_i hn
      have hp : g.program.selectorMaxPower = 0 := by omega
      exact ⟨ws,Seed.done (by rw [hp]; exact hw),he.single.mono (by decide)⟩
  · rename_i hn
    have hl : l.sortedSimple.length = 0 := by omega
    have hp := rt.no_columns h hl
    exact ⟨xs,Seed.done (by rw [hp,hl]; exact hs),Exec.nil.mono (by decide)⟩

theorem begin_runs (h : Board l g B c) (rt : Route l g ids) :
    ∃ vy ys, Represents vy (batch l) ∧ Core l g ys 0 (fun _ => 0) ∧
      Exec c ⟨[],[]⟩ (.stmts (beginVm l g.program))
        (atOp l g vy 0 (.lit 0) [] [] ys) 880 := by
  obtain ⟨vy,ws,hy,hw,he⟩ := prepare_runs h
  obtain ⟨ys,hs,hf⟩ := fill_runs h rt hw hy
  refine ⟨vy,ys,hy,hs,((he.append hf).append (registers_run h vy ys)).mono ?_⟩
  have := fill_size l.sortedSimple.length g.program (ylit l.memory.selectorAccMptr) (yvar "r")
  rw [List.length_append]
  have hr : (prepare g.program (ylit (ySlot l))).length = 4 := rfl
  omega

theorem Script.first (h : Script vk l g frame B O rows parts) (hb : Host l g B c table)
    (ctx : PartialCtx) :
    ∃ vy top ys A, Driven l g B O rows ys A ∧
      Exec c ⟨[],[]⟩ (.stmts (beginVm l g.program ++
        [running ctx g.program (Syntax.Qvm.replies l O) table]))
        (atOp l g vy g.program.len top [] [] ys) (g.program.len+1013) := by
  obtain ⟨vy,ws,hy,hw,he⟩ := begin_runs hb.board h.route
  obtain ⟨x,ys,A,hA,hr⟩ := h.drive hb hy hw ctx (.lit 0)
  exact ⟨vy,x,ys,A,hA,(he.append hr.single).mono (by have := begin_size l g.program; omega)⟩

#assert_axioms fill_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms begin_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms fill_runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms begin_runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.first [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret
