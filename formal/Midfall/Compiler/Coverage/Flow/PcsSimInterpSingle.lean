import Midfall.Compiler.Coverage.Flow.PcsSimInterpCompute
import Midfall.Compiler.Coverage.Flow.PcsSimInterpUpdate

/-! The singleton path performs exactly one inversion of the specified point difference. -/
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


open PcsCode (invName prefixProducts)
variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}
theorem guard_single :
    (make l i [r₀'] ts).guard (x3At l) = minus (x3At l) (point l r₀') := by
  rw [Row.guard,Row.factors,size,ite_eq_left (show [r₀'].length = 1 from rfl),deltas_eq]
  exact unit_left (minus (x3At l) (point l r₀'))

theorem single (h : s.vars = frame l rs v) (hv : v.value.canonical = some a₀) (hp : r₀' ∈ rs)
    (ha : DataAt cs ctx l i k [b₀] s.heap)
    (hc : ctx.inverses.lookup ((make l i [r₀'] [b₀]).guard (x3At l)) =
      some (make l i [r₀'] [b₀]).inverse) :
    Raw cs ctx 62 2600 s [yblock (PcsCode.interpolateSet i [r₀'] rs k)]
      (finish l rs s ctx ((make l i [r₀'] [b₀]).guard (x3At l))
        (termStep (x2At l) (x3At l) a₀ (make l i [r₀'] [b₀]))) := by
  rw [guard_single] at hc ⊢
  let d := minus (x3At l) (point l r₀')
  let z := Vm.Term.load (4,i)
  let t := s.push "dx0" (.field d)
  let u := t.inverse ctx.scratch "dx0_inv" d z
  have hh := Active.start h
  have hs := ha.refs.supply
  have ht : Active l rs v t := hh.push (by decide +kernel) (by decide +kernel)
  have hu : Active l rs v u := by
    obtain ⟨ls,hl,hr⟩ := ht.push (x := "dx0_inv") (w := .field z)
      (by decide +kernel) (by decide +kernel)
    exact ⟨ls,hl,hr⟩
  have hd : Read ctx 0 t (slot cs 63 (yvar "dx0")) (.field d) :=
    Read.latest (by decide) (by decide) hs (by decide +kernel)
  have hi : Read ctx 1 u (slot cs 63 (yvar "dx0_inv")) (.field z) :=
    Read.localAt (by decide) (by decide) hs (by decide +kernel) get_head
  have hu' : DataAt cs ctx l i k [b₀] u.heap := ha.keep Writes.forget
  have he := hu'.proof (D := 60) (d := 2) hu (by decide) (by decide)
  have hf := hu'.eval (s := u) (D := 59) (d := 3) (j := 0)
    (a₀ := b₀) (by decide) (by decide) rfl
  have hg := Read.diff (d := 1) (D := 61) (by decide) (by decide) hs hu.modulus he.scalar hf
  have hx := Read.product (d := 0) (D := 63) (by decide) (by decide)
    hs hu.modulus hg.scalar hi.scalar
  have h₀ := Raw.init (ctx := ctx) (d := 60) (k := 2000) (x := "dx0")
    (by decide) (hh.diff hs hp)
  have h₁ := Raw.inverse (d := 60) (k := 2000) (x := "dx0_inv") (by decide) hd.scalar hc
  have h₂ := Raw.init (d := 60) (k := 2000) (x := "eval") (by decide) hx
  exact block h hs hv ((h₀.append h₁).append h₂)
    (hu.push (by decide +kernel) (by decide +kernel)) get_head rfl rfl rfl

#assert_axioms guard_single [propext, Classical.choice, Quot.sound] native []
#assert_axioms single [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
