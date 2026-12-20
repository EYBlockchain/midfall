import Midfall.Compiler.Coverage.Flow.PcsSimInterpProducts

/-! Forward and reverse traversal rules for explicit symbolic state functions. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open Vm.Execution (times plus)
open Opening (minus)
variable {a₀ b₀ : Vm.Term}
variable {body : Nat → Body} {α : Type}

theorem Raw.reverse (inv : Nat → State) (hk : 1 ≤ k) (hi : i ≤ n)
    (h : ∀ j, i ≤ j → j < n → Raw cs ctx d k (inv (j+1)) (body j) (inv j)) :
    Raw cs ctx d k (inv n) (((List.range n).drop i).reverse.flatMap body) (inv i) := by
  obtain ⟨_,hr,rfl⟩ := Reaches.reverse (fun j t => inv j = t) (body := body) hk hi rfl
    (fun j hj hj' _ ht => ht ▸ (h j hj hj').post rfl)
  exact hr

theorem Raw.drop (inv : Nat → State) (hk : 1 ≤ k) (hi : i ≤ n)
    (h : ∀ j, i ≤ j → j < n → Raw cs ctx d k (inv j) (body j) (inv (j+1))) :
    Raw cs ctx d k (inv i) (((List.range n).drop i).flatMap body) (inv n) := by
  obtain ⟨_,hr,rfl⟩ := Reaches.drop (fun j t => inv j = t) (body := body) hk hi rfl
    (fun j hj hj' _ ht => ht ▸ (h j hj hj').post rfl)
  exact hr

theorem Raw.range (inv : Nat → State) (hk : 1 ≤ k) (n : Nat)
    (h : ∀ j, j < n → Raw cs ctx d k (inv j) (body j) (inv (j+1))) :
    Raw cs ctx d k (inv 0) ((List.range n).flatMap body) (inv n) :=
  Raw.drop inv hk (Nat.zero_le n) (fun _ _ => h _)

theorem drop_step {xs : List α} {x : α} (h : xs[i]? = some x) :
    xs.drop i = x :: xs.drop (i+1) := by
  have hh : (xs.drop i)[0]? = some x := by rw [List.getElem?_drop,Nat.add_zero,h]
  rw [←List.drop_drop]
  generalize he : xs.drop i = tt at *
  cases tt <;> cases hh
  rfl

#assert_axioms Raw.reverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Raw.drop [propext, Classical.choice, Quot.sound] native []
#assert_axioms drop_step [propext, Classical.choice, Quot.sound] native []
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
