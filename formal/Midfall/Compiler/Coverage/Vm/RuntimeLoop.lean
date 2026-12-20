import Midfall.Compiler.Coverage.Vm.RuntimeHere

/-! A statement-level loop invariant, indexed by the exact sequence of decoded arithmetic operations. -/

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

def Walking (c : Context) (ctx : PartialCtx) (p : QuotientProgram) (a : Replies)
    (table : Source.Table) (s : Machine) (ops : List Arithmetic.Op) (t : Machine) : Prop :=
  ∀ {d u}, 1000 ≤ d →
    Exec c t (.loop progress [] (driver ctx p a table)) u d →
    Exec c s (.loop progress [] (driver ctx p a table)) u (ops.length+d)

def opcode (op : Arithmetic.Op) : Locals := [("q_op",.lit (word op.code))]

theorem quiet_op (op : Arithmetic.Op) : quiet (opcode op) := rfl

namespace Walking

theorem nil : Walking c ctx prog replies table s [] s := by
  intro d u _ h
  rwa [List.length_nil,Nat.zero_add]

theorem append (h : Walking c ctx prog replies table s ops t)
    (h' : Walking c ctx prog replies table t ops' u) :
    Walking c ctx prog replies table s (ops ++ ops') u := by
  intro d r hd hr
  rw [List.length_append,Nat.add_assoc]
  exact h (by omega) (h' hd hr)

theorem each (h : Board l g B c) (hr : Room l xs) (hf : Here g ix [op₀])
    (act : Exec c (atOp l g vy (ix+1) top stk (opcode op₀) xs)
      (.stmt (activeOp ctx g.program replies table))
      (atOp l g vy (ix + width [op₀]) top' stk' (opcode op₀) ys) k)
    (hk : k ≤ 990 := by decide) :
    Walking c ctx g.program replies table (atOp l g vy ix top stk [] xs) [op₀]
      (atOp l g vy (ix+width [op₀]) top' stk' [] ys) := by
  intro d u hd hu
  have hn : quiet [] := rfl
  have hi : ix < g.program.len := by
    have := hf.single.fits
    rw [List.length_cons] at this
    omega
  have hp := hn.pc (l := l) (g := g) (vy := vy) (ix := ix) (dep := depth stk)
    (top := top) (flag := busy stk) (xs := xs) (c := c)
  have he := hp.less hn.endPC (by omega) h.endPC
  have ho := Exec.letVal (read_byte h hn hr hf.single vy top (depth stk) (busy stk)) "q_op"
  have hx := advance_pc (l := l) (c := c) (g := g) (vy := vy) (top := top)
    (ix := ix) (dep := depth stk) (flag := busy stk) (xs := xs) (quiet_op op₀) 1
  have hbody := state_scope (es := opcode op₀) (ns := [])
    (ho.cons (hx.cons (act.cons Exec.nil))) rfl
  rw [List.length_singleton,Nat.add_comm]
  exact Exec.iter he hbody Exec.unit hu

theorem action {label : YulSemantics.Literal} {raw : Source.Body}
    (h : Board l g B c) (hr : Room l xs) (hf : Here g ix [op₀])
    (hs : found op₀.code (Syntax.Qvm.arms ctx g.program replies) = some (label,raw))
    (hp : close 61 table armNames raw = block)
    (act : Exec c (atOp l g vy (ix+1) top stk (opcode op₀) xs)
      (.stmt (.block block))
      (atOp l g vy (ix+1+op₀.payload.length) top' stk' (opcode op₀) ys) k)
    (hk : 1 ≤ k := by decide) (hu : k ≤ 989 := by decide) :
    Walking c ctx g.program replies table (atOp l g vy ix top stk [] xs) [op₀]
      (atOp l g vy (ix+width [op₀]) top' stk' [] ys) := by
  refine each (k := k+1) h hr hf ?_ (by omega)
  rw [width_one,← Nat.add_assoc]
  exact dispatched rfl hs hp act hk

theorem done (h : Walking c ctx g.program replies table s ops
      (atOp l g vy g.program.len top [] [] xs)) :
    Exec c s (.loop progress [] (driver ctx g.program replies table))
      (atOp l g vy g.program.len top [] [] xs) (ops.length+1000) := by
  have hn : quiet [] := rfl
  apply h le_rfl
  exact (Exec.endLoop (hn.pc.lessOff hn.endPC) _ _).mono (by decide)

end Walking

#assert_axioms quiet_op [propext, Classical.choice, Quot.sound] native []
#assert_axioms Walking.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Walking.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Walking.each [propext, Classical.choice, Quot.sound] native []
#assert_axioms Walking.action [propext, Classical.choice, Quot.sound] native []
#assert_axioms Walking.done [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

