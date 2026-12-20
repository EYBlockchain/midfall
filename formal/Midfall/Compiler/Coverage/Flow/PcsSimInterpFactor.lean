import Midfall.Compiler.Coverage.Flow.PcsSimInterpDiff

/-! Symbolic execution of one basis-factor multiplication, including the initial literal one. -/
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


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}

open PcsCode (factor)
def label (j : Nat) := numbered "lbasis_" j

theorem factor_one (ha : Supply Typing.common cs) (h : Active l rs v s)
    (hj : r₀' ∈ rs) (hk : r₁ ∈ rs) (hw : w.value.canonical = some a₀) :
    Raw cs ctx 61 2000 (s.push (label j) w)
      [factor j (rotRef rs r₀') (rotRef rs r₁)]
      (s.push (label j) (.field (times a₀ (minus (point l r₀') (point l r₁))))) := by
  let t := s.push (label j) w
  have ht : Active l rs v t := h.more (.numbered lb (by decide) .nil)
  have he : Scalar ctx 1 t (slot cs 63 (yvar (label j))) a₀ :=
    ⟨_,Read.named (by decide) (by decide) ha lb get_head,hw⟩
  have hf : Read ctx 1 t (slot cs 63 (subFrom (yvar (rotRef rs r₀')) (yvar (rotRef rs r₁))))
      (.field (minus (point l r₀') (point l r₁))) :=
    Read.diff (by decide) (by decide) ha ht.modulus
      (ht.at_ref ha (by decide) (by decide) hj).scalar
      (ht.at_ref ha (by decide) (by decide) hk)
  exact Raw.assign (by decide)
    (Read.product (by decide) (by decide) ha ht.modulus he hf.scalar) set_head

theorem field_canonical (a : Vm.Term) :
    (Reading.field a).value.canonical = some a := rfl
theorem one_canonical : (Reading.known 1).value.canonical = some (.lit 1) := by kernel_rfl
theorem zero_canonical : (Reading.known 0).value.canonical = some (.lit 0) := by kernel_rfl

#assert_axioms factor_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms one_canonical [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
