import Midfall.Compiler.Coverage.Vm.CellsRun
import Midfall.Compiler.DirectFamilies.Check

/-! Exact constant substitution and byte-address readback for typed stores. -/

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

open Midfall.Lowering.Inline

theorem closedWrite (w : Write) (f : Nat) (table : Source.Table) (sh : List String) :
    (inlineScan f table sh [w.emit]).blks = [w.emit] := by
  cases f with
  | zero => rfl
  | succ n =>
    change ([.exprStmt (.builtin .mstore [num w.dst, inExpr 63 w.rhs.emit table sh])] :
      Source.Body) = _
    rw [Direct.Structured.tree_closed]
    rfl

theorem closed (ws : List Write) (f : Nat) (table : Source.Table) (sh : List String) :
    (inlineScan f table sh (ws.map Write.emit)).blks = ws.map Write.emit := by
  cases f with
  | zero => rfl
  | succ n =>
    induction ws generalizing sh with
    | nil => rfl
    | cons w ws ih =>
      exact (inlineScan_append n table sh [w.emit] (ws.map Write.emit)).trans
        (congrArg₂ (· ++ ·) (closedWrite ..) (ih _))

theorem no_bind (ws : List Write) : (ws.map Write.emit).flatMap boundOf = [] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih,Write.emit,boundOf]

theorem no_shadow (ws : List Write) : Pow.nonshadow (ws.map Write.emit) = true := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact ih

theorem lookup_map {A H : Type} {ds : List A} {i : A} {loc : A → Nat} (f : A → H)
    (h : Function.Injective loc) (hi : i ∈ ds) :
    (ds.map (fun j => (loc j,f j))).lookup (loc i) = some (f i) := by
  induction ds with
  | nil => contradiction
  | cons j js ih =>
    rw [List.map_cons,List.lookup_cons]
    by_cases he : loc i = loc j
    · rw [h he,beq_self_eq_true]
    rw [beq_eq_false_iff_ne.mpr he]
    exact ih (List.mem_cons.mp hi |>.resolve_left (fun hh => he (congrArg _ hh)))

theorem lookup_input (hp : p ∈ B.addresses) :
    B.fields.lookup p = some (Direct.Structured.load p) :=
  lookup_map Direct.Structured.load Function.injective_id hp

theorem At.initial (hp : p % 32 = 0) (hf : c.fixed.lookup p = none)
    (hx : c.fields.lookup p = some X) : At c [] p (form X) := by
  refine ⟨.field X,?_,Represents.field _⟩
  rw [Vm.Execution.read,List.lookup_nil]
  simp only [hp,true_or,ite_true,hf,hx]
  rfl

#assert_axioms closedWrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_shadow [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_input [propext, Classical.choice, Quot.sound] native []
#assert_axioms At.initial [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

