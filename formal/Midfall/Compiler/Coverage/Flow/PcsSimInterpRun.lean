import Midfall.Compiler.Coverage.Flow.PcsSimInterpWalk

/-! Complete symbolic execution and memory footprint of interpolation, including the final scalar store. -/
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

variable {rows : List Row}
def addr (l : Vm.Plan) := pn l.memory.fEvalMptr
def answer (l : Vm.Plan) (rows : List Row) := fValue rows (x2At l) (x3At l)

structure Output (ctx : Context) (l : Vm.Plan) (rows : List Row) (s t : State) : Prop where
  vars : t.vars = []
  table : t.table = []
  guards : t.guards = s.guards ++ Opening.guards rows (x3At l)
  writes : ∃ β, Writes s.heap β ctx.scratch 192 ∧ Writes β t.heap (addr l) 32
  stored : Opening.load t.heap (addr l) = some (.field (answer l rows))

theorem run (h : Input cs l (rotations out) s) (hset : Sets cs ctx l out bs rows s)
    (ht : s.table = []) (hs : Safe (addr l) 32) :
    ∃ t, Series cs ctx s [PcsCode.interpolation out] t ∧ Output ctx l rows s t := by
  obtain ⟨t,hr,v,hf,_,hv,hg,hw⟩ := hset.walk
  have hn : 0 < rows.length := by rw [hset.indexed.size]; exact hset.indexed.plan.positive
  replace hv := hv hn
  rw [List.drop_zero] at hv hg
  subst v
  have he : Read ctx 0 t (slot cs 63 (yvar "f_eval")) (.field (answer l rows)) :=
    Read.localAt (by decide) (by decide) h.refs.supply (by decide +kernel)
      ((Active.start hf).fixed_get (by decide +kernel))
  have store := Raw.store (d := 61) (k := 2600) (by decide)
    (Read.const (by decide) (by decide) h.refs.fEval) he hs
  have blk := ((begin_block h).append hr).append store
  exact ⟨_,Series.single blk h.vars ht,rfl,rfl,hg,⟨_,hw,.word⟩,load_insert⟩

#assert_axioms run [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
