import Midfall.Compiler.Coverage.Flow.PcsSimEvalMatrix

/-! Live scalar addresses and x₁ powers at an individual point set. -/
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


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

structure Cell (cs : Source.Table) (l : Vm.Plan) (α : Opening.Heap) (wd : Generator.Word) :
    Prop where
  mem : wd.ptr.loc = .memory
  ptr : ∀ D, 0 < D → slot cs D (ptrExpr wd.ptr) = ylit (evalAddr l wd)
  safe : Safe (evalAddr l wd) 32
  load : Opening.load α (evalAddr l wd) = some (.field (scalar l wd))

theorem Cell.read (h : Cell cs l s.heap wd) (hd : d+1 < 32) (hD : 0 < D) :
    Read ctx d s (slot cs (D+1) (GenAstPcs.wordExpr wd)) (.field (scalar l wd)) := by
  rw [GenAstPcs.wordExpr,h.mem]
  change Read ctx d s (yop .mload [slot cs D (ptrExpr wd.ptr)]) _
  rw [h.ptr D hD]
  exact Read.load (by omega) (Read.number hd _) h.safe h.load

theorem Cell.address (h : Cell cs l α wd) (hd : d < 32) (hD : 0 < D) :
    Read ctx d s (slot cs D (ptrExpr wd.ptr)) (.known (evalAddr l wd)) := by
  rw [h.ptr D hD]
  exact Read.number hd _

theorem Cell.frame (h : Cell cs l α wd) (hw : Writes α β p q)
    (ho : Outside (evalAddr l wd) 32 p q) : Cell cs l β wd :=
  ⟨h.mem,h.ptr,h.safe,hw.load ho h.load⟩

structure Assets (cs : Source.Table) (l : Vm.Plan) (n m : Nat) (es : List CommitmentEntry)
    (α : Opening.Heap) : Prop where
  refs : Literals cs l
  width : ∀ c ∈ es, c.evals.length = n
  count : es.length ≤ m
  limit : m ≤ 2000
  powers : Powers.Values l m α
  safe : Safe (Powers.addr l) (m * 32)
  cells : ∀ c ∈ es, ∀ wd ∈ c.evals, Cell cs l α wd

structure Separate (l : Vm.Plan) (m : Nat) (es : List CommitmentEntry) (p q : Nat) : Prop where
  powers : Outside (Powers.addr l) (m * 32) p q
  cells : ∀ c ∈ es, ∀ wd ∈ c.evals, Outside (evalAddr l wd) 32 p q

theorem Assets.frame (h : Assets cs l n m es α) (hw : Writes α β p q)
    (ho : Separate l m es p q) : Assets cs l n m es β := by
  refine ⟨h.refs,h.width,h.count,h.limit,?_,h.safe,?_⟩
  · exact fun _ hi hj => hw.load (ho.powers.symm.shrink (cell_bound hj)).symm (h.powers _ hi hj)
  · exact fun c hc w hd => (h.cells c hc w hd).frame hw (ho.cells c hc w hd)

theorem Assets.power (h : Assets cs l n m es s.heap) (hi : 0 < i) (he : i < m)
    (hd : d+2 < 32) (hD : 0 < D) :
    Read ctx d s (slot cs (D+2) (x1Pow i)) (.field (powTerm 2 i)) :=
  Read.wordAt hd hD h.refs.powers (cell_safe h.safe he) (h.powers i hi he)

theorem Assets.length (h : Assets cs l n m es α) (hi : i ≤ es.length) :
    (prefixRows l n m es i).length = n :=
  Evaluations.length h.width hi h.count

#assert_axioms Cell.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assets.frame [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
