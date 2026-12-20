import Midfall.Compiler.Coverage.Vm.RuntimeSelScale

/-! Complete selector instruction and one iteration of the actual byte-driven loop. -/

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

open Midfall.CheckedGenerator.Arithmetic (two)

theorem select_store (h : Board l g B c) (hn : quiet ns)
    (hs : Core l g xs M A) (hj : j < l.sortedSimple.length) (hk : k ≤ g.program.selectorMaxPower)
    (hv : Represents top α) (vy : Value) (ix : Nat) :
    ∃ ys z, Core l g ys M (replace A j (A j * batch l ^ k + α)) ∧
      Exec c (state l g vy ix 0 top false (selectLocals j k top ns) xs)
        (.stmts (selectorStore g.program (ylit l.memory.selectorAccMptr) (yvar "r")))
        (state l g vy ix 0 top false (accLocals l j k top ns z) ys) 32 := by
  have he := selector_ptr (c := c) (l := l) (g := g) (ix := ix)
    (vy := vy) (top := top) (j := j) (k := k) (ns := ns) (xs := xs)
  have ha := Exec.letVal he "q_target_ptr"
  let σ := state l g vy ix 0 top false (targetLocals l j k top ns) xs
  have hp : Eval c σ (yvar "q_target_ptr") (.lit (word (bucket l j))) 1 := Eval.at_local rfl
  obtain ⟨x,hx,hx'⟩ := hs.bucketAt h hj hp
  have hb := Exec.letVal hx "q_sel_acc"
  obtain ⟨z,hz,hc⟩ := scale_gap h hn hs hk hx' vy top ix
  let t := state l g vy ix 0 top false (accLocals l j k top ns z) xs
  have hu := hn.acc l j k top z
  have hw : Eval c t (yvar "q_target_ptr") (.lit (word (bucket l j))) 2 := Eval.var rfl (by decide)
  have hacc : Computes c t (yvar "q_sel_acc") (A j * batch l ^ k) 1 := ⟨z,Eval.at_local rfl,hz⟩
  have hval : Computes c t (yvar "q_eval") α 1 := ⟨top,Eval.at_local rfl,hv⟩
  obtain ⟨ys,hout,hd⟩ := hs.writeSelector h hj hw (hacc.plus hval hu.mod)
  exact ⟨ys,z,hout,(ha.cons (hb.cons (hc.cons hd.single))).mono (by decide)⟩

theorem selector_action (h : Board l g B c) (hn : quiet ns)
    (hy : Represents vy (batch l)) (hs : Core l g xs M A) (hv : Represents top α)
    (hf : Fetched g ix (j :: two k)) (hj : j < l.sortedSimple.length)
    (hk : k ≤ g.program.selectorMaxPower) :
    ∃ ys, Core l g ys (M * batch l) (replace A j (A j * batch l ^ k + α)) ∧
      Exec c (state l g vy ix 0 top true ns xs)
        (.stmt (.block (foldAt g.program (ylit l.memory.selectorAccMptr) (yvar "r"))))
        (state l g vy (ix+3) 0 top false ns ys) 64 := by
  have ha := read_selector h hn hs.room hf hj hk vy top
  obtain ⟨ws,hmain,hb⟩ := advance_main h (hn.select j k) hy hs (ix+3) top
  obtain ⟨ys,z,hout,hc⟩ := select_store h hn hmain hj hk hv vy (ix+3)
  refine ⟨ys,hout,?_⟩
  exact (state_scope (ns := ns) (es := accLocals l j k top [] z)
    ((ha.append hb).append hc) rfl).mono (by
      simp only [List.length_append,selectorHeader,advanceMain,List.length_cons,List.length_nil]
      decide)

theorem selector_walk (h : Host l g B c table) (hf : Here g ix [.selector j k])
    (hy : Represents vy (batch l)) (hs : Core l g xs M A) (hv : Represents top α)
    (hj : j < l.sortedSimple.length) (hk : k ≤ g.program.selectorMaxPower)
    (ctx : PartialCtx) (a : Replies) :
    ∃ ys, Core l g ys (M * batch l) (replace A j (A j * batch l ^ k + α)) ∧
      Walking c ctx g.program a table (atOp l g vy ix top [α] [] xs) [.selector j k]
        (atOp l g vy (ix+width [.selector j k]) top [] [] ys) := by
  have ho : g.program.opUsage.foldSelector = true := by
    rw [h.board.addr.usage]; exact hf.enabled
  obtain ⟨ys,hc,ha⟩ := selector_action h.board (quiet_op (.selector j k)) hy hs hv hf.body hj hk
  exact ⟨ys,hc,Walking.action (stk := [α]) (stk' := []) h.board hs.room hf
    (selectFoldSelector ho) (bucket_closed h.names) ha⟩

#assert_axioms select_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms selector_action [propext, Classical.choice, Quot.sound] native []
#assert_axioms selector_walk [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

