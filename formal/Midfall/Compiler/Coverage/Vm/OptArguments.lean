import Midfall.Compiler.Coverage.Vm.OptRows

/-! Typed argument stores contain no local variables or legacy loops. The optimizer's argument rewrites are identities on these exact statements. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

open Qvm (nodes)

open Direct (Tree Write)

theorem rename_num (n p : Nat) : Emit.renameExpr n (num p) = num p := by
  cases n <;> rfl

theorem rename_tree (n : Nat) (w : Tree) : Emit.renameExpr n w.emit = w.emit := by
  induction w generalizing n with
  | lit => exact rename_num _ _
  | load =>
    cases n with
    | zero => rfl
    | succ n => simp only [Tree.emit,Emit.renameExpr,List.map_cons,List.map_nil,rename_num]
  | plus x y hx hy | times x y hx hy =>
    cases n with
    | zero => rfl
    | succ n => simp only [Tree.emit,Emit.renameExpr,List.map_cons,List.map_nil,hx,hy,rename_num]
  | neg x hx =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        simp only [Tree.emit,Emit.renameExpr,List.map_cons,List.map_nil,hx,rename_num]

theorem rename_write (w : Write) : Emit.rename 64 w.emit = w.emit := by
  change (.exprStmt (.builtin .mstore [num w.dst, Emit.renameExpr 62 w.rhs.emit]) : Stmt) = w.emit
  rw [rename_tree]
  rfl

theorem arguments_closed (hi : OptimizerInput b fs) :
    Direct.Structured.closedFamilies cs fs = fs := by
  obtain ⟨ws,rfl,_⟩ := hi.families
  exact Interpret.closed ws 63 cs []

theorem arguments_body (hi : OptimizerInput b fs) :
    Emit.argumentDecl b fs =
      .funDef "qo_arguments" [] [] (Emit.modulusAt b.layout :: fs) := by
  obtain ⟨ws,rfl,_⟩ := hi.families
  rw [Emit.argumentDecl,List.map_map]
  have h : Emit.rename 64 ∘ Write.emit = Write.emit := funext rename_write
  rw [h]

theorem arguments_compact (hi : OptimizerInput b fs) :
    CompactDirect.Families.compact b (Emit.argumentDecl b fs) = Emit.argumentDecl b fs := by
  rw [arguments_body hi]
  obtain ⟨ws,rfl,_⟩ := hi.families
  unfold CompactDirect.Families.compact
  rw [CompactDirect.Families.rewrite,List.map_cons,List.map_map]
  have h : CompactDirect.Families.rewrite (CompactDirect.Families.literals b) 63 ∘ Write.emit =
      Write.emit := by funext w; rfl
  rw [h]
  rfl

#assert_axioms rename_num [propext, Classical.choice, Quot.sound] native []
#assert_axioms rename_tree [propext, Classical.choice, Quot.sound] native []
#assert_axioms rename_write [propext, Classical.choice, Quot.sound] native []
#assert_axioms arguments_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms arguments_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms arguments_compact [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
