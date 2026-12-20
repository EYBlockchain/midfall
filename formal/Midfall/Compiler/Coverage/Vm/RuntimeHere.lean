import Midfall.Compiler.Coverage.Vm.RuntimeReduce
import Midfall.Compiler.Coverage.SyntaxQvmUsage

/-! Each generated instruction is reachable in the actual opcode and auxiliary token switches. -/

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

def instructions (g : PlannedQuotient) := Arithmetic.program g.plan.selectorFold 0 g.plan.items

def width (ops : List Arithmetic.Op) := (bytes ops).length

def Here (g : PlannedQuotient) (ix : Nat) (ops : List Arithmetic.Op) :=
  Fetched g ix (bytes ops) ∧ ops ⊆ instructions g ∧ Octets (bytes (instructions g))

theorem width_append (ops ops' : List Arithmetic.Op) :
    width (ops ++ ops') = width ops + width ops' := by
  rw [width,bytes_append,List.length_append]
  rfl

theorem width_one (op : Arithmetic.Op) : width [op] = 1 + op.payload.length := by
  simp [width,bytes,Arithmetic.Op.bytes,Nat.add_comm]

theorem digits (ho : Octets (bytes ops)) : Octets (ops.filterMap Arithmetic.Op.token) := by
  intro t ht
  obtain ⟨op,hm,he⟩ := List.mem_filterMap.mp ht
  have hp : t ∈ op.payload := by
    cases op with
    | load x =>
      cases x <;> simp [Arithmetic.Op.payload,Arithmetic.Op.token] at he ⊢
      · exact he.symm
      · exact .inl he.symm
    | _ => cases he
  exact ho t (List.mem_flatMap.mpr ⟨op,hm,List.mem_cons_of_mem _ hp⟩)

namespace Here

theorem left (h : Here g ix (ops ++ ops')) : Here g ix ops := by
  rw [Here,bytes_append] at h
  exact ⟨h.1.left,(List.append_subset.mp h.2.1).1,h.2.2⟩

theorem right (h : Here g ix (ops ++ ops')) : Here g (ix + width ops) ops' := by
  rw [Here,bytes_append] at h
  exact ⟨h.1.right,(List.append_subset.mp h.2.1).2,h.2.2⟩

theorem single (h : Here g ix [op₀]) :
    Fetched g ix (op₀.code :: op₀.payload) := by
  have hp := h.1
  simpa only [bytes,List.flatMap_cons,List.flatMap_nil,List.append_nil,Arithmetic.Op.bytes] using hp

theorem body (h : Here g ix [op₀]) : Fetched g (ix+1) op₀.payload := h.single.rest

theorem enabled (h : Here g ix [op₀]) :
    usedHas (Arithmetic.build g.plan).usedOps op₀.code = true :=
  (Syntax.Qvm.used_ops _ _).mpr (List.mem_map.mpr ⟨_,h.2.1 List.mem_cons_self,rfl⟩)

theorem token (h : Here g ix [op₀]) (ht : op₀.token = some j) :
    usedHas (Arithmetic.build g.plan).usedMemTokens j = true :=
  (Syntax.Qvm.used (digits h.2.2) _).mpr
    (List.mem_filterMap.mpr ⟨_,h.2.1 List.mem_cons_self,ht⟩)

end Here

structure Host (l : Vm.Plan) (g : PlannedQuotient) (B : Bindings) (c : Context)
    (table : Source.Table) : Prop where
  board : Board l g B c
  names : Constants l table

#assert_axioms width_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms width_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms digits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Here.left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Here.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Here.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Here.body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Here.enabled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Here.token [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

