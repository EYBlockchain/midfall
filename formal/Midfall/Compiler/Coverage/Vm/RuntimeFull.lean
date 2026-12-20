import Midfall.Compiler.Coverage.Vm.RuntimeResult

/-! All generated QVM statements run through the final result and leave no locals. Each byte covers at most one instruction and the fixed overhead fits the generator's 1024 units. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)
open Direct.Structured (Bindings Output)
open Direct (Tree Write)
open Midfall.Generator (PlannedQuotient QuotientProgram QuotientSelectorTail SelectorFoldPlan)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Midfall.Generator.QuotientBlocks (QuotientIdentityParts)
open Midfall.Generator.QuotientFoldCompute (selectorTailUpdates)
open Midfall.Lowering.GenAst (yop ylit yvar ylet yset yfor yblock yif yexpr)
open Syntax.Qvm (Replies)
variable {l : Vm.Plan} {g : PlannedQuotient} {n i j k d : Nat} {ctx : PartialCtx}
  {c : Context} {xs ys ws : Cells} {vy top x : Value} {ns : Locals}
  {M : Formal.Algebra} {A A' : Nat → Formal.Algebra}
  {B : Bindings} {O : Output} {vk : Key} {table : Source.Table}
  {frame : Vm.Frame} {rows : Direct.Gates} {parts : QuotientIdentityParts}
  {o : CertOut} {s : Machine}

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

theorem Script.last (h : Script vk l g frame B O rows parts) (hb : Board l g B c)
    (hd : Driven l g B O rows xs A) (vy top : Value) :
    ∃ ys x, Room l ys ∧ checkResults l (nativeRows B.input rows O) ys = true ∧
      Exec c (stopped l g vy top xs)
        (.stmts (lastCode l g.program (Syntax.Qvm.replies l O))) (returned l g vy top x ys)
        965 := by
  obtain ⟨ws,ha,he⟩ := store_all hb hd.core h.native.trash.shape (stopped l g vy top xs).vars
  rw [endValue,← native_total] at ha
  obtain ⟨us,A',hu,hc,hr⟩ := tail_runs h hb ha hd.final vy top
  obtain ⟨ys,x,hy,hw,hf⟩ := return_run hb hu hc vy top
  have ht := h.native.trash.bound
  have hn := tails_size h hb
  have hz : (Syntax.Qvm.tests g.program).length = 3 := rfl
  refine ⟨ys,x,hy,hw,?_⟩
  apply ((((guard_runs hb xs vy top).append he).append hr).append hf).mono
  simp only [stores,List.length_map,List.length_append]
  omega

theorem Script.staged (h : Script vk l g frame B O rows parts) (hb : Host l g B c table)
    (ctx : PartialCtx) :
    ∃ ys vy top x, Room l ys ∧ checkResults l (nativeRows B.input rows O) ys = true ∧
      Exec c ⟨[],[]⟩
        (.stmts (Interpret.staged l ctx g.program (Syntax.Qvm.replies l O) table))
        (returned l g vy top x ys) (g.program.len+1013) := by
  obtain ⟨vy,top,xs,A,hd,he⟩ := h.first hb ctx
  obtain ⟨ys,x,hy,hw,hr⟩ := h.last hb.board hd vy top
  refine ⟨ys,vy,top,x,hy,hw,(he.append hr).mono ?_⟩
  rw [List.length_append,List.length_singleton]
  have := begin_size l g.program
  omega

theorem Script.full (h : Script vk l g frame B O rows parts) (hb : Host l g B c table)
    (ctx : PartialCtx) :
    ∃ ys, Safe l B ys ∧ checkResults l (nativeRows B.input rows O) ys = true ∧
      Exec c ⟨[],[]⟩ (.stmts (body l ctx g.program (Syntax.Qvm.replies l O) table))
        ⟨[],ys⟩ (g.program.len+1024) := by
  obtain ⟨ys,vy,top,x,hy,hw,hr⟩ := h.staged hb ctx
  let endLocals := (returned l g vy top x ys).vars
  have hh : Exec c ⟨[],[]⟩
      (.stmt (yblock (Interpret.staged l ctx g.program (Syntax.Qvm.replies l O) table)))
      ⟨[],ys⟩ (g.program.len+1013+1) :=
    Exec.restore_length (vs := []) (raw := endLocals) (vs' := [])
      (by rw [List.append_nil]; exact hr) (quiet_staged ..) rfl rfl
  refine ⟨ys,hb.board.safe hy,hw,?_⟩
  unfold body Lowering.GenAst.emitQProgramFail
  exact ((Exec.declaration _ _ _ _).cons hh.single).mono (by omega)

#assert_axioms Script.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.staged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Script.full [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret
