import Midfall.Compiler.Coverage.Flow.PcsSimInterpReady

/-! Multiply recovered x₃ differences in the same order used by Row.value. -/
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
def denominatorCode (m : Nat) :=
  [ylet "den_inv" (yvar (invName m 0))] ++ ((List.range m).drop 1).map PcsCode.denominator

def denState (s : State) (ds : List Vm.Term) (n : Nat) :=
  s.push "den_inv" (.field (accum ds n))

theorem Inverted.denState (h : Inverted l rs v ds bs' s) :
    Inverted l rs v ds bs' (Interpolation.denState s ds i) :=
  h.push (by decide +kernel) (by decide +kernel)

theorem denFirst (ha : Supply Typing.common cs) (h : Inverted l rs v ds bs' s)
    (hn : 0 < ds.length) :
    Raw cs ctx 61 2000 s [ylet "den_inv" (yvar (invName ds.length 0))] (denState s ds 1) := by
  have hh := List.getElem?_eq_getElem hn
  rw [denState,accum_step hh,accum_zero,unit_left,invName,ite_eq_left hn]
  exact Raw.init (by decide) (Read.named (by decide) (by decide) ha dxi (h.dxInv hh))

theorem denNext (ha : Supply Typing.common cs) (h : Inverted l rs v ds bs' s)
    (hi : i < ds.length) :
    Raw cs ctx 61 2000 (denState s ds i) [PcsCode.denominator i] (denState s ds (i+1)) := by
  have hh := List.getElem?_eq_getElem hi
  have ht := h.denState (i := i)
  have he : Read ctx 1 (denState s ds i) (slot cs 63 (yvar "den_inv")) (.field (accum ds i)) :=
    Read.latest (by decide) (by decide) ha (by decide +kernel)
  have hf : Read ctx 1 (denState s ds i) (slot cs 63 (yvar (numbered "dx_inv_" i))) (.field ds[i]) :=
    Read.named (by decide) (by decide) ha dxi (ht.dxInv hh)
  rw [show denState s ds (i+1) = s.push "den_inv" (.field (times (accum ds i) ds[i])) from
    by rw [denState,accum_step hh]]
  exact Raw.assign (by decide)
    (Read.product (by decide) (by decide) ha ht.active.modulus he.scalar hf.scalar) set_head

theorem denominator (ha : Supply Typing.common cs) (h : Inverted l rs v ds bs' s)
    (hn : 0 < ds.length) :
    Raw cs ctx 61 2000 s (denominatorCode ds.length) (s.push "den_inv" (.field (product ds))) := by
  have he : denState s ds ds.length = s.push "den_inv" (.field (product ds)) := by
    rw [denState,accum_full]
  rw [←he,denominatorCode,←PcsTyping.single_map]
  exact (denFirst ha h hn).append (Raw.drop (denState s ds) (by decide)
    (show 1 ≤ ds.length from hn) (fun _ _ hi => denNext ha h hi))

#assert_axioms denFirst [propext, Classical.choice, Quot.sound] native []
#assert_axioms denNext [propext, Classical.choice, Quot.sound] native []
#assert_axioms denominator [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
