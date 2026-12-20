import Midfall.Compiler.Coverage.Vm.RuntimeCore

/-! The dense accumulator advances once for both gate targets, including every selector-only gate. -/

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

def withEval (top : Value) (ns : Locals) := ("q_eval",top) :: ns

theorem quiet.withEval (h : quiet ns) (top : Value) : quiet (Interpret.withEval top ns) :=
  h.more _ rfl

theorem boundary_single (h : Board l g B c) (hn : quiet ns) :
    Eval c (state l g vy ix 0 top true ns xs)
      (yop .iszero [yop .and [yvar "q_has_top",yop .eq
        [yvar "q_sp",ylit g.program.stackMptr]]]) (.lit 0) 4 := by
  rw [h.addr.stack]
  exact (Eval.arith .and (hn.hasTop.mono (k := 2) (by decide))
    (hn.sp.eqOn (Eval.literal _)) (r := 1) rfl).nonzero

theorem advance_main (h : Board l g B c) (hn : quiet ns) (hy : Represents vy (batch l))
    (hs : Core l g xs M A) (ix : Nat) (top : Value) :
    ∃ ys, Core l g ys (M * batch l) A ∧
      Exec c (state l g vy ix 0 top true ns xs) (.stmts (advanceMain g.program (yvar "r")))
        (state l g vy ix 0 top false (withEval top ns) ys) 15 := by
  have he := boundary_single (vy := vy) (ix := ix) (top := top) (xs := xs) h hn
  have hb := hn.topVal (l := l) (g := g) (vy := vy) (ix := ix) (dep := 0)
    (flag := true) (top := top) (xs := xs) (c := c)
  have hq := hn.withEval top
  have hu := hq.set_hasTop (l := l) (g := g) (vy := vy) (ix := ix) (dep := 0)
    (flag := true) (flag' := false) (top := top) (xs := xs) (c := c) (Eval.literal 0)
  let σ := state l g vy ix 0 top false (withEval top ns) xs
  have hv : Computes c σ (yvar "y") (batch l) 2 :=
    ⟨_,hq.challenge.mono (by decide),hy⟩
  obtain ⟨ys,hs',ha⟩ := hs.writeMain (s := σ) h
    ((hs.mainAt (s := σ) h).times hv (hq.mod.mono (by decide)))
  have hr := (Exec.skip he fail).cons ((Exec.letVal hb "q_eval").cons (hu.cons ha.single))
  exact ⟨ys,hs',hr.mono (by decide)⟩

theorem main_action (h : Board l g B c) (hn : quiet ns) (hy : Represents vy (batch l))
    (hs : Core l g xs M A) (ix : Nat) (hv : Represents top α) :
    ∃ ys, Core l g ys (M * batch l + α) A ∧
      Exec c (state l g vy ix 0 top true ns xs) (.stmt (.block (foldMain g.program (yvar "r"))))
        (state l g vy ix 0 top false ns ys) 32 := by
  obtain ⟨ws,hm,hf⟩ := advance_main h hn hy hs ix top
  let σ := state l g vy ix 0 top false (withEval top ns) ws
  have hq := hn.withEval top
  have hx : Computes c σ (yvar "q_eval") α 2 := ⟨top,Eval.var rfl (by decide),hv⟩
  obtain ⟨ys,hs',ha⟩ := hm.writeMain (s := σ) h
    ((hm.mainAt (s := σ) h).plus hx (hq.mod.mono (by decide)))
  refine ⟨ys,hs',?_⟩
  exact (state_scope (ns := ns) (es := [("q_eval",top)]) (hf.append ha.single) rfl).mono
    (by simp only [advanceMain,List.length_cons,List.length_nil]; decide)

theorem main_walk (h : Host l g B c table) (hf : Here g ix [.main])
    (hy : Represents vy (batch l)) (hs : Core l g xs M A) (hv : Represents top α)
    (ctx : PartialCtx) (a : Replies) :
    ∃ ys, Core l g ys (M * batch l + α) A ∧
      Walking c ctx g.program a table (atOp l g vy ix top [α] [] xs) [.main]
        (atOp l g vy (ix+width [.main]) top [] [] ys) := by
  have ho : g.program.opUsage.foldMain = true := by rw [h.board.addr.usage]; exact hf.enabled
  obtain ⟨ys,hc,ha⟩ := main_action h.board (quiet_op .main) hy hs (ix+1) hv
  exact ⟨ys,hc,Walking.action (stk := [α]) (stk' := []) h.board hs.room hf (selectFoldMain ho) (main_closed h.names) ha⟩

#assert_axioms quiet.withEval [propext, Classical.choice, Quot.sound] native []
#assert_axioms boundary_single [propext, Classical.choice, Quot.sound] native []
#assert_axioms advance_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms main_action [propext, Classical.choice, Quot.sound] native []
#assert_axioms main_walk [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

