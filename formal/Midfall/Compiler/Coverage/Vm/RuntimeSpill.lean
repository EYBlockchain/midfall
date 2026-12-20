import Midfall.Compiler.Coverage.Vm.RuntimeWrites

/-! Spilling the previous register top never changes an input, coefficient, stack predecessor, or accumulator. -/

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

theorem save_spill (h : Board l g B c) (hn : quiet ns) (ht : Represents top α)
    (hd : dep < g.build.maxStack) :
    Exec c (state l g vy ix dep top true ns xs) (.stmt (spill g.program))
      (state l g vy ix (dep+1) top true ns ((wordAt l dep,top.reduce) :: xs)) 12 := by
  have hs := hn.sp (l := l) (g := g) (vy := vy) (ix := ix) (dep := dep) (top := top)
    (flag := true) (xs := xs) (c := c)
  have hh := h.stackBefore hd
  have hb := h.storage.bound
  have hg : Eval c (state l g vy ix dep top true ns xs)
      (yop .gt [yvar "q_sp",ylit g.program.guards.stackLast]) (.lit 0) 2 := by
    rw [h.addr.last]
    exact hs.greaterOff (Eval.literal _) (by omega) (by omega)
  have hx := Exec.store hs hn.topVal (nat_word (by omega)) ht.1 (h.stack hd).2 (h.stack hd).1.2
  let ws := (wordAt l dep,top.reduce) :: xs
  have hs' := hn.sp (l := l) (g := g) (vy := vy) (ix := ix) (dep := dep) (top := top)
    (flag := true) (xs := ws) (c := c)
  have ha := hn.set_sp (dep' := dep+1) (Eval.arith .add hs' (Eval.literal 32) (word_add _ _))
  have hr := (Exec.skip hg fail).cons (hx.cons ha.single)
  have hm := hr.same rfl (by simp only [state,List.length_append,List.length_cons])
  exact (Exec.branch (hn.hasTop (flag := true)) (by decide +kernel) hm).mono (by decide)

theorem push_spill (h : Board l g B c) (hn : quiet ns) (hr : Room l xs)
    (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack) (vy : Value) (ix : Nat) :
    ∃ ys, Room l ys ∧ Preserves l xs ys ∧ Backed l ys stk ∧
      Exec c (atOp l g vy ix top stk ns xs) (.stmt (spill g.program))
        (state l g vy ix stk.length top (busy stk) ns ys) 12 := by
  cases stk with
  | nil =>
    refine ⟨xs,hr,.refl,True.intro,?_⟩
    exact (Exec.skip (hn.hasTop (flag := false)) _).mono (by decide)
  | cons a stk =>
    rw [List.length_cons] at hd
    refine ⟨_,hr.push (h.allowStack (show stk.length < _ by omega)),.push,
      Backed.spill hs,save_spill (dep := stk.length) h hn hs.1 (by omega)⟩

theorem assign_new (hn : quiet ns)
    (h : Eval c (state l g vy ix dep top flag ns xs) e x d) (hd : 1 ≤ d) :
    Exec c (state l g vy ix dep top flag ns xs) (.stmts
      [yset "q_top" e, yset "q_has_top" (ylit 1)])
      (state l g vy ix dep x true ns xs) (d+3) := by
  have hm := hn.set_hasTop (flag' := true) (c := c) (l := l) (g := g)
    (vy := vy) (ix := ix) (dep := dep) (xs := xs) (top := x) (flag := flag) (Eval.literal 1)
  exact ((hn.set_topVal h).cons hm.single).mono (by omega)

theorem advance_pc (hn : quiet ns) (k : Nat) :
    Exec c (state l g vy ix dep top flag ns xs)
      (.stmt (yset "q_pc" (yop .add [yvar "q_pc",ylit k])))
      (state l g vy (ix+k) dep top flag ns xs) 3 :=
  hn.set_pc (Eval.arith .add hn.pc (Eval.literal _) (pc_add ..))

#assert_axioms save_spill [propext, Classical.choice, Quot.sound] native []
#assert_axioms push_spill [propext, Classical.choice, Quot.sound] native []
#assert_axioms assign_new [propext, Classical.choice, Quot.sound] native []
#assert_axioms advance_pc [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

