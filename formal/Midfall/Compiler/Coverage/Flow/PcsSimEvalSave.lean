import Midfall.Compiler.Coverage.Flow.PcsSimEvalRolled

/-! Persist exactly one contiguous vector in the evaluation bank. -/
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

def addr (l : Vm.Plan) := pn l.memory.qEvalSetMptr

def baseAt (l : Vm.Plan) (o : Nat) := cellAt (addr l) o

def Saved (α : Opening.Heap) (p : Nat) (ts : List Vm.Term) : Prop :=
  ∀ i a, ts[i]? = some a → Opening.load α (cellAt p i) = some (.field a)

theorem Saved.keep (ha : Saved α p as₀) (hw : Writes α β q n)
    (ho : Outside p (as₀.length*32) q n) : Saved β p as₀ :=
  fun _ _ hi => hw.load
    (ho.symm.shrink (cell_bound (List.getElem?_eq_some_iff.mp hi).choose)).symm (ha _ _ hi)

structure Saving (s : State) (p : Nat) (ts : List Vm.Term) (i : Nat) (t : State) : Prop where
  vars : t.vars = s.vars
  guards : t.guards = s.guards
  writes : Writes s.heap t.heap p (ts.length*32)
  saved : ∀ j a, ts[j]? = some a → j < i → Opening.load t.heap (cellAt p j) = some (.field a)

theorem Saving.next (h : Saving s p as₀ i t) (hi : i < as₀.length) :
    Saving s p as₀ (i+1) (t.write (cellAt p i) (.field as₀[i])) := by
  refine ⟨h.vars,h.guards,h.writes.trans (Writes.word.widen (cell_bound hi)),?_⟩
  intro j a hj hj'
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj') with rfl|h'
  · rw [List.getElem?_eq_getElem hi] at hj
    cases hj; exact load_insert
  · exact (cell_keep h'.ne).load (h.saved j a hj h')

theorem Saving.saved_all (h : Saving s p as₀ as₀.length t) : Saved t.heap p as₀ :=
  fun _ _ hi => h.saved _ _ hi (List.getElem?_eq_some_iff.mp hi).choose

theorem save (h : Literals cs l) (hf : FreshVars ls)
    (hp : Safe (baseAt l p) (as₀.length * 32)) :
    Reaches cs ctx 62 2600 (registers s ls as₀) ((List.range as₀.length).map (persist p))
      (Saving (registers s ls as₀) (baseAt l p) as₀ as₀.length) := by
  apply Reaches.map (Saving (registers s ls as₀) (baseAt l p) as₀) (by decide)
  · exact ⟨rfl,rfl,.refl,by intro _ _ _ hi;omega⟩
  intro j hj t ht
  have hr : Read ctx 0 t (slot cs 63 (yvar (evaluationName j))) (.field as₀[j]) := by
    apply Read.named (by decide) (by decide) h.supply stem
    rw [ht.vars]
    exact hf.get (List.getElem?_eq_getElem hj)
  have hh := Raw.writeAt (d := 61) (k := 2600) (i := p+j) (by decide) h.evalSet hr
    (by rw [←cell_add]; exact cell_safe hp hj)
  rw [←cell_add] at hh
  exact ⟨_,hh,ht.next hj⟩

#assert_axioms save [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
