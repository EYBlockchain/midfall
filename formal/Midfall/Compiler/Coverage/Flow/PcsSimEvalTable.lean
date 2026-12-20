import Midfall.Compiler.Coverage.Flow.PcsSimEvalStraight

/-! A row-major index is a physical offset into the rolled source-pointer table. -/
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

theorem offset_lt (hi : i < m) (hj : j < n) : i*n+j < m*n := by
  have h := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at h
  omega

theorem offset_eq {j' i' : Nat} (hj : j < n) (hj' : j' < n) (he : i*n+j = i'*n+j') :
    i = i' ∧ j = j' := by
  rcases lt_trichotomy i i' with h|rfl|h
  · have := offset_lt h hj; omega
  · omega
  · have := offset_lt h hj'; omega

def Index (n : Nat) (es : List CommitmentEntry) (q : Nat) (wd : Generator.Word) : Prop :=
  ∃ i j a, es[i]? = some a ∧ a.evals[j]? = some wd ∧ q = i*n+j

theorem Index.bound (h : Assets cs l n m es α) (hx : Index n es q wd) :
    q < es.length * n := by
  obtain ⟨i,j,a,hi,hj,rfl⟩ := hx
  apply offset_lt (List.getElem?_eq_some_iff.mp hi).choose
  rw [← h.width a (List.mem_of_getElem? hi)]
  exact (List.getElem?_eq_some_iff.mp hj).choose

theorem Index.cell (h : Assets cs l n m es α) (hx : Index n es q wd) :
    Cell cs l α wd := by
  obtain ⟨i,j,a,hi,hj,_⟩ := hx
  exact h.cells a (List.mem_of_getElem? hi) wd (List.mem_of_getElem? hj)

theorem Index.unique {wd' : Generator.Word} (h : Assets cs l n m es α)
    (hx : Index n es q wd) (hy : Index n es q wd') : wd = wd' := by
  obtain ⟨i,j,a,hi,hj,rfl⟩ := hx
  obtain ⟨i',j',a',hi',hj',he⟩ := hy
  have hz {u r : Nat} {e : CommitmentEntry} {w : Generator.Word}
      (hu : es[u]? = some e) (hr : e.evals[r]? = some w) : r < n := by
    rw [← h.width e (List.mem_of_getElem? hu)]
    exact (List.getElem?_eq_some_iff.mp hr).choose
  obtain ⟨rfl,rfl⟩ := offset_eq (hz hi hj) (hz hi' hj') he
  cases Option.some.inj (hi.symm.trans hi')
  exact Option.some.inj (hj.symm.trans hj')

def Record (s : State) (p q : Nat) : Prop :=
  Opening.load s.heap p = some (.lit (tag q)) ∧ (p,q) ∈ s.table

def record (s : State) (p q : Nat) : State :=
  s.write p (.known q) ((p,q)::s.table)

theorem record_at : Record (record s p q) p q := ⟨load_insert,List.mem_cons_self⟩

theorem Record.keep (h : Record s (cellAt p i) q) (hne : i ≠ j) :
    Record (record s (cellAt p j) k) (cellAt p i) q :=
  ⟨(cell_keep hne).load h.1,List.mem_cons_of_mem _ h.2⟩

structure Prepared (l : Vm.Plan) (n p : Nat) (es : List CommitmentEntry) (s : State)
    (q : Nat) (t : State) : Prop where
  vars : t.vars = s.vars
  guards : t.guards = s.guards
  writes : Writes s.heap t.heap p (es.length * n * 32)
  bound : ∀ i v, (i,v) ∈ t.table → i+32 ≤ cellAt p q
  records : ∀ i wd, Index n es i wd → i < q → Record t (cellAt p i) (evalAddr l wd)

theorem Prepared.start (hs : s.table = []) : Prepared l n p es s 0 s := by
  refine ⟨rfl,rfl,.refl,?_,fun _ _ _ hi => by omega⟩
  rw [hs]
  simp

theorem Prepared.next (ha : Assets cs l n m es s.heap) (hx : Index n es q wd)
    (h : Prepared l n p es s q t) :
    Prepared l n p es s (q+1) (record t (cellAt p q) (evalAddr l wd)) := by
  refine ⟨h.vars,h.guards,h.writes.trans (Writes.word.widen (cell_bound (hx.bound ha))),?_,?_⟩
  · intro i v hv
    rcases List.mem_cons.mp hv with hv|hv
    · cases hv; rw [cell_next]
    · exact (h.bound i v hv).trans (by rw [cell_next];omega)
  · intro i w hi hi'
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi') with rfl|h'
    · rw [hx.unique ha hi]
      exact record_at
    · exact (h.records i w hi h').keep h'.ne

#assert_axioms Index.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Prepared.next [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
