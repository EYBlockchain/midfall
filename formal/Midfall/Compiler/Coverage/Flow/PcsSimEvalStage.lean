import Midfall.Compiler.Coverage.Flow.PcsSimEvalTable

/-! Every generated stage store publishes the address of exactly one scalar cell. -/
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

theorem prepare (ha : Assets cs l n m es s.heap) (hp : Safe p (es.length*n*32)) (hs : s.table = []) :
    Reaches cs ctx 62 2600 s ((enumIdx es).flatMap (stage p n))
      (Prepared l n p es s (es.length*n)) := by
  let inv := Prepared l n p es s
  apply Reaches.enum (fun i => inv (i*n)) (by decide) es
  · rw [Nat.zero_mul]
    exact Prepared.start hs
  intro i a hi t ht
  have hw := ha.width a (List.mem_of_getElem? hi)
  change Reaches cs ctx 62 2600 t _ (inv ((i+1)*n))
  rw [Nat.succ_mul]
  suffices Reaches cs ctx 62 2600 t (stage p n (i,a)) (inv (i*n+a.evals.length)) by
    rwa [hw] at this
  apply Reaches.enumerate (fun j => inv (i*n+j)) (by decide) a.evals ht
  intro j wd hj u hu
  have hx : Index n es (i*n+j) wd := ⟨i,j,a,hi,hj,rfl⟩
  have hd := cell_safe hp (hx.bound ha)
  have hf : Fresh u.table (cellAt p (i*n+j)) := fun _ _ hv => Or.inl (hu.bound _ _ hv)
  exact ⟨_,Raw.stage (by decide) (Read.number (by decide) (cellAt p (i*n+j)))
    ((hx.cell ha).address (by decide) (by decide)) hd hf,hu.next ha hx⟩

structure Rolled (cs : Source.Table) (l : Vm.Plan) (n m p : Nat) (es : List CommitmentEntry)
    (t : State) : Prop extends Assets cs l n m es t.heap where
  table : Safe p (es.length*n*32)
  records : ∀ i wd, Index n es i wd → Record t (cellAt p i) (evalAddr l wd)

theorem Prepared.rolled (ha : Assets cs l n m es s.heap) (hp : Safe p (es.length*n*32))
    (ho : Separate l m es p (es.length*n*32)) (ht : Prepared l n p es s (es.length*n) t) :
    Rolled cs l n m p es t :=
  ⟨ha.frame ht.writes ho,hp,fun i wd hx => ht.records i wd hx (hx.bound ha)⟩

def cursors (l : Vm.Plan) (p n i : Nat) : Locals :=
  [("eval_p",.known (cellAt p (i*n))),("pow_p",.known (cellAt (Powers.addr l) i))]

def locals (l : Vm.Plan) (p n i : Nat) : Locals :=
  [("pow",.field (powTerm 2 i)),("i",.known i)] ++ cursors l p n i

def current (l : Vm.Plan) (p n m : Nat) (es : List CommitmentEntry) (s : State) (i : Nat) :=
  registers s (cursors l p n i) (prefixRows l n m es i)

theorem fresh_cursors : FreshVars (cursors l p n i) :=
  (.cons (.cons .nil (by decide) (by decide +kernel)) (by decide) (by decide +kernel))

theorem fresh_locals : FreshVars (locals l p n i) :=
  (.cons (.cons fresh_cursors (by decide) (by decide +kernel)) (by decide) (by decide +kernel))

theorem cur_size (h : Assets cs l n m es s.heap) (hi : i ≤ es.length) :
    (current l p n m es s i).vars.length = 2+n := by
  simp only [current,registers,List.length_append,vals_length,h.length hi]
  rfl

#assert_axioms prepare [propext, Classical.choice, Quot.sound] native []
#assert_axioms cur_size [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
