import Midfall.Compiler.Coverage.Flow.PcsSimInterpPoints

/-! Recover the ordered factors of a symbolic product when its first term is a difference. -/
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


namespace Interpolation

noncomputable section

open Opening (x2At x3At byPower rotate minus product batch recover fValue termStep
  qAt Row guards adjust)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)
open Evaluations (result baseAt)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

inductive Shape : Vm.Term → Prop
  | sub (a b : Vm.Term) : Shape (.add a (.neg b))
  | product (a b : Vm.Term) : Shape (.mul a b)

theorem Shape.times_eq (ha : Shape a₀) (hb : Shape b₀) : times a₀ b₀ = .mul a₀ b₀ := by
  cases ha <;> cases hb <;> rfl

theorem Shape.start (ha : Shape a₀) : times (.lit 1) a₀ = a₀ := by
  cases ha <;> rfl

def spine : Vm.Term → List Vm.Term
  | .mul a b => spine a ++ [b]
  | x => [x]

theorem unfold_fold (ha : Shape a₀) (hs : ∀ b ∈ as₀, Shape b) :
    Shape (as₀.foldl times a₀) ∧ spine (as₀.foldl times a₀) = spine a₀ ++ as₀ := by
  induction as₀ generalizing a₀ with
  | nil => exact ⟨ha,(List.append_nil _).symm⟩
  | cons x xs ih =>
    rw [List.foldl_cons,ha.times_eq (hs _ List.mem_cons_self)]
    have hi := ih (.product a₀ x) (fun _ hx => hs _ (List.mem_cons_of_mem _ hx))
    refine ⟨hi.1,?_⟩
    rw [hi.2,spine,List.append_assoc,List.singleton_append]

theorem unfold_product (ha : Shape a₀) (hs : ∀ b ∈ as₀, Shape b) :
    Shape (product (a₀::as₀)) ∧ spine (product (a₀::as₀)) = spine a₀ ++ as₀ := by
  rw [product,List.foldl_cons,ha.start]
  exact unfold_fold ha hs

theorem shape_product (hne : 0 < as₀.length) (h : ∀ b ∈ as₀, Shape b) : Shape (product as₀) := by
  cases as₀ with
  | nil => cases hne
  | cons x xs =>
    exact (unfold_product (h _ List.mem_cons_self)
      (fun _ hx => h _ (List.mem_cons_of_mem _ hx))).1

theorem shape_minus (r : Int) (a : Vm.Term) : Shape (minus (point l r) a) := by
  rw [point_diff]; exact .sub _ _

theorem shape_dx (a : Vm.Term) : Shape (minus (x3At l) a) := .sub _ _

#assert_axioms unfold_product [propext, Classical.choice, Quot.sound] native []
#assert_axioms shape_product [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
