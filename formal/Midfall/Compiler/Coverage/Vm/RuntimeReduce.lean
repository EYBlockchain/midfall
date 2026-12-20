import Midfall.Compiler.Coverage.Vm.RuntimeOffset

/-! Total execution of the arithmetic reduction opcodes, including negation of literal zero. -/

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

def combineOp (mul : Bool) : Op := if mul then .mulmod else .addmod
noncomputable def combine (mul : Bool) (u v : Formal.Algebra) := if mul then u*v else u+v

theorem quiet.combine (hn : quiet ns) (mul : Bool) (hv : Represents top β)
    (hh : Written xs (wordAt l dep) α) (hi : wordAt l dep < 2^256) (g : PlannedQuotient)
    (vy : Value) (ix : Nat) (c : Context) :
    Computes c (state l g vy ix dep top true ns xs)
      (yop (combineOp mul) [yop .mload [yvar "q_sp"],yvar "q_top",yvar "r"])
      (Interpret.combine mul α β) 3 := by
  have ht : Computes c (state l g vy ix dep top true ns xs) (yvar "q_top") β 2 :=
    ⟨_,hn.topVal.mono (by decide),hv⟩
  have hp := hn.sp (l := l) (g := g) (vy := vy) (ix := ix) (dep := dep)
    (top := top) (flag := true) (xs := xs) (c := c)
  have hread := hh.read.atExpr hp (nat_word hi)
  cases mul
  · exact hread.plus ht (hn.mod.mono (by decide))
  · exact hread.times ht (hn.mod.mono (by decide))

theorem reduce_two (h : Board l g B c) (hn : quiet ns) (mul : Bool)
    (hs : Stack l xs top (β :: α :: stk)) (hd : (β :: α :: stk).length ≤ g.build.maxStack)
    (vy : Value) (ix : Nat) :
    ∃ x, Stack l xs x (combine mul α β :: stk) ∧
      Exec c (atOp l g vy ix top (β :: α :: stk) ns xs)
        (.stmt (.block (reduceOp g.program (combineOp mul) (yvar "r"))))
        (atOp l g vy ix x (combine mul α β :: stk) ns xs) 64 := by
  let dep := stk.length
  have hd' : dep < g.build.maxStack := by simp only [List.length_cons] at hd; omega
  have hs' := h.stackBefore hd'
  have hb := h.storage.bound
  have hp := hn.sp (l := l) (g := g) (vy := vy) (ix := ix) (dep := dep+1)
    (top := top) (flag := true) (xs := xs) (c := c)
  have hh : Eval c (state l g vy ix (dep+1) top true ns xs)
      (yop .eq [yvar "q_sp",ylit g.program.stackMptr]) (.lit 0) 2 := by
    rw [h.addr.stack]
    exact hp.eqOff (Eval.literal _) (by unfold wordAt; omega) (by rw [slot_add]; omega)
  have he : word (wordAt l (dep+1)) - word 32 = word (wordAt l dep) := by
    rw [slot_add,sub]
  have ha := hn.set_sp (dep' := dep) (Eval.arith .sub hp (Eval.literal 32) he)
  obtain ⟨x,hx,hv⟩ := hn.combine mul hs.1 hs.2.1 (by change wordAt l dep < _; omega) g vy ix c
  have hm := hn.set_topVal hx
  have hr := (Exec.skip hh fail).cons (ha.cons hm.single)
  refine ⟨x,⟨hv,hs.2.2⟩,?_⟩
  exact (hr.same rfl (by simp only [state,List.length_append,List.length_cons])).mono (by decide)

theorem negate_top (hn : quiet ns) (hs : Stack l xs top (α :: stk))
    (g : PlannedQuotient) (c : Context) (vy : Value) (ix : Nat) :
    ∃ x, Stack l xs x (-α :: stk) ∧
      Exec c (atOp l g vy ix top (α :: stk) ns xs)
        (.stmt (.block (negateOp (yvar "r")))) (atOp l g vy ix x (-α :: stk) ns xs) 64 := by
  have ht : Computes c (atOp l g vy ix top (α :: stk) ns xs) (yvar "q_top") α 1 :=
    ⟨_,hn.topVal,hs.1⟩
  obtain ⟨x,hx,hv⟩ := ht.neg hn.mod
  have hr := (hn.set_topVal hx).single
  refine ⟨x,⟨hv,hs.2⟩,?_⟩
  exact (hr.same rfl (by simp only [state,List.length_append,List.length_cons])).mono (by decide)

#assert_axioms quiet.combine [propext, Classical.choice, Quot.sound] native []
#assert_axioms reduce_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms negate_top [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

