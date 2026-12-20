import Midfall.Compiler.Coverage.Vm.RuntimeTape

/-! Executing the exact emitted postfix expression leaves the native symbolic gate value on top. -/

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

open Midfall.Generator (qMemTheta qMemInstanceEval QuotientMem QuotientExpr)
open Qvm.Emit (Placed tree)
open Midfall.CheckedGenerator.Arithmetic (emit values stack)
variable {frame : Vm.Frame} {expr : Direct.Expr FrR} {slot : Direct.Slot}

def Located (_l : Vm.Plan) (B : Bindings) (u : Direct.Slot) (offset : Nat) : Prop :=
  offset ∈ B.addresses ∧ B.input.read u = .load (0,offset)

inductive Operand (l : Vm.Plan) (B : Bindings) (u : Direct.Slot) : QuotientMem → Prop
  | instance_ (h : Located l B u (pn l.memory.instanceEvalMptr)) :
      Operand l B u (.token qMemInstanceEval)
  | theta (j : Nat) (hj : j < 4294967296) (h : Located l B u (pn l.memory.thetaMptr+j)) :
      Operand l B u (.tokenOffset qMemTheta j)

def Operands (l : Vm.Plan) (B : Bindings) (frame : Vm.Frame) (e : Direct.Expr FrR) :=
  ∀ u ∈ Vm.slots e, Operand l B u (Vm.alloc frame u)

theorem stack_positive (x : QuotientExpr) : 0 < stack x := by
  induction x <;> simp only [stack] <;> omega

theorem at_head {v : FrR} (hp : Placed g.build.consts n [frWord v]) :
    g.build.consts[n]? = some (frWord v) := by
  obtain ⟨pre,post,hn,h⟩ := hp
  rw [h,← hn,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl

theorem Tape.operand {mem : QuotientMem}
    (h : Host l g B c table) (hr : Room l xs) (hf : Here g ix [.load mem])
    (hs : Stack l xs top stk) (hd : stk.length < g.build.maxStack)
    (hu : Operand l B slot mem) :
    Tape l g c table ctx replies vy ix xs top stk [.load mem]
      (form (B.input.read slot) :: stk) := by
  cases hu with
  | instance_ hp =>
    rw [hp.2]
    exact Tape.publicInput h hr hf hs hd hp.1
  | theta j hj hp =>
    rw [hp.2]
    exact Tape.theta h hr hf hs hd hj hp.1

theorem Tape.expression (h : Host l g B c table)
    (hr : Room l xs) (hs : Stack l xs top stk)
    (hf : Here g ix (emit n (tree frame expr))) (hp : Placed g.build.consts n (values (tree frame expr)))
    (hd : stk.length + stack (tree frame expr) ≤ g.build.maxStack)
    (hu : Operands l B frame expr) :
    Tape l g c table ctx replies vy ix xs top stk (emit n (tree frame expr))
      (form (gate B.input expr) :: stk) := by
  unfold Operands at hu
  induction expr generalizing ix n xs top stk with
  | constant | simpleSelector =>
    exact Tape.constant h hr hf hs hd (at_head hp)
  | slot u => exact Tape.operand h hr hf hs hd (hu u List.mem_cons_self)
  | negated e ih =>
    change Here g ix (emit n (tree frame e) ++ [.neg]) at hf
    apply Tape.bind (ih hr hs hf.left hp hd hu)
    intro x ys hy hx
    exact Tape.neg h hy hf.right hx
  | sum a b ih jh | product a b ih jh =>
    rw [Vm.slots,List.forall_mem_append] at hu
    simp only [tree,Vm.toExpr,values,stack,emit,gate,Formal.form_plus,Formal.form_times]
      at hp hd hf ⊢
    change stk.length + max (stack (tree frame a)) (1 + stack (tree frame b)) ≤ g.build.maxStack at hd
    have ha := hf.left.left
    have hb := hf.left.right
    have hz := hf.right
    apply Tape.bind (ops' := [_])
    · apply Tape.bind (ih hr hs ha hp.left (by omega) hu.1)
      intro x ys hy hx
      exact jh hy hx hb hp.right (by rw [List.length_cons]; omega) hu.2
    · intro x ys hy hx
      have hb' := stack_positive (tree frame b)
      first | exact Tape.add h hy hz hx (by omega) | exact Tape.mul h hy hz hx (by omega)

#assert_axioms stack_positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms at_head [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.operand [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tape.expression [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

