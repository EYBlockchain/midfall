import Midfall.Compiler.Coverage.Flow.PcsSimEvalOffsets

/-! Every output vector is disjoint from every other vector and the reusable pointer table. -/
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


namespace Evaluations

open Opening (weights powTerm)
open Vm.Execution (plus times)
open PcsProof (scalar vector combineRow content matrix evalAddr)
open PcsCode (evaluationName block3 foldAt seed persist staged stage advance cursor)
variable {es : List CommitmentEntry} {entry : CommitmentEntry} {wd : Generator.Word}
  {α β : Opening.Heap} {as₀ bs₀ : List Vm.Term} {a₀ b₀ : Vm.Term}


open Pcs.Render (powerCount)
open PcsText (offset slots)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping} {rs : List Int}
  {cap o : Nat}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def tableBase (l : Vm.Plan) := l.memory.pcsQEvalSourceTableMptr

def capacity (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping) :=
  Pcs.rolled bs out.pointSets * 32

def Unchanged (l : Vm.Plan) (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping)
    (p n : Nat) :=
  Outside p n (tableBase l) (capacity out bs) ∧ Outside p n (addr l) (total out * 32)

def Change (l : Vm.Plan) (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping)
    (α β : Opening.Heap) :=
  ∀ ⦃p n⦄, 0 < n → Unchanged l out bs p n → Still α β p n

theorem Change.refl : Change l out bs α α := fun _ _ _ _ => .refl

theorem Change.trans {γ : Opening.Heap} (h : Change l out bs α β) (h' : Change l out bs β γ) :
    Change l out bs α γ := fun _ _ hi hp => (h hi hp).trans (h' hi hp)

theorem Unchanged.inside (h : Unchanged l out bs p n) (hh : Encloses p n q m) :
    Unchanged l out bs q m :=
  ⟨(h.1.symm.shrink hh).symm,(h.2.symm.shrink hh).symm⟩

structure Input (cs : Source.Table) (l : Vm.Plan) (out : Generator.IntermediateSets)
    (bs : Pcs.Render.Grouping) (s : State) : Prop where
  refs : Literals cs l
  planned : Pcs.Planned l.meta_ l.data out bs
  powers : Powers.Values l (powerCount bs) s.heap
  powersSafe : Safe (Powers.addr l) (powerCount bs*32)
  powersIntact : Unchanged l out bs (Powers.addr l) (powerCount bs*32)
  evals : Safe (addr l) (total out * 32)
  table : Safe (tableBase l) (capacity out bs)
  apart : Outside (addr l) (total out * 32) (tableBase l) (capacity out bs)
  cells : ∀ c ∈ out.commitments, ∀ wd ∈ c.evals, Cell cs l s.heap wd
  cellsIntact : ∀ c ∈ out.commitments, ∀ wd ∈ c.evals, Unchanged l out bs (evalAddr l wd) 32

theorem Input.frame (h : Input cs l out bs s) (hw : Change l out bs s.heap t.heap) :
    Input cs l out bs t := by
  refine ⟨h.refs,h.planned,?_,h.powersSafe,h.powersIntact,h.evals,h.table,h.apart,?_,h.cellsIntact⟩
  · exact fun i hi hj => (hw (by decide) (h.powersIntact.inside (cell_bound hj))).load
      (h.powers i hi hj)
  · intro c hc wd hd
    have hu := h.cells c hc wd hd
    exact ⟨hu.mem,hu.ptr,hu.safe,(hw (by decide) (h.cellsIntact c hc wd hd)).load hu.load⟩

theorem Input.assets (h : Input cs l out bs s) (he : bs[i]? = some es)
    (hr : out.pointSets[i]? = some rs) :
    Assets cs l rs.length (powerCount bs) es s.heap := by
  have hw {c : CommitmentEntry} (hc : c ∈ es) := h.planned.groups.width h.planned.indexed he hr hc
  exact ⟨h.refs,fun _ hx => (hw hx).2.1,power_bound (List.mem_of_getElem? he),
    power_limit h.planned,h.powers,h.powersSafe,fun _ hx => h.cells _ (hw hx).2.2⟩

theorem Input.separate (h : Input cs l out bs s) (he : bs[i]? = some es)
    (hr : out.pointSets[i]? = some rs) :
    Separate l (powerCount bs) es (tableBase l) (capacity out bs) := by
  have hw {c : CommitmentEntry} (hc : c ∈ es) := h.planned.groups.width h.planned.indexed he hr hc
  exact ⟨h.powersIntact.1,fun _ hx _ hd => (h.cellsIntact _ (hw hx).2.2 _ hd).1⟩

theorem Input.size (h : Input cs l out bs s) (he : bs[i]? = some es)
    (hr : out.pointSets[i]? = some rs) :
    (result l (powerCount bs) es).length = rs.length := by
  obtain ⟨e,es,rfl,_⟩ := Pcs.Render.first_safe h.planned (List.mem_of_getElem? he)
  exact result_size (h.assets he hr)

#assert_axioms Input.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.size [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
