import Midfall.Compiler.Coverage.Flow.PcsSimEvalCells

/-! An invariant for the q_eval_set registers across seed, accumulate and store. -/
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

def vals (ts : List Vm.Term) : Locals := fields "q_eval_set_" ts

def registers (s : State) (ls : Locals) (ts : List Vm.Term) : State :=
  {s with vars := ls ++ vals ts}

theorem vals_length (ts : List Vm.Term) : (vals ts).length = ts.length := fields_length ..

theorem stem : "q_eval_set_" ∈ PcsText.stems := by decide +kernel

structure FreshVars (ls : Locals) : Prop where
  r : Apart "r" ls
  evals : ∀ i, Apart (evaluationName i) ls

theorem FreshVars.nil : FreshVars [] := ⟨.nil,fun _ => .nil⟩

theorem FreshVars.cons (ha : FreshVars ls) (hx : "r" ≠ x) (hs : PcsText.stem x ∉ PcsText.stems) :
    FreshVars ((x,v)::ls) :=
  ⟨.cons hx ha.r,fun i => .cons (numbered_static stem hs i) (ha.evals i)⟩

theorem FreshVars.modulus (ha : FreshVars ls) :
    get "r" (ls ++ vals as₀) = some R := by
  rw [ha.r.get]
  have hr : Apart "r" (vals as₀) := names_fixed stem (by decide +kernel)
  simpa only [List.append_nil,show get "r" [] = some R from rfl] using hr.get (ks := [])

theorem FreshVars.get (ha : FreshVars ls) (hv : as₀[i]? = some a₀) :
    get (evaluationName i) (ls ++ vals as₀) = some (.field a₀) := by
  rw [(ha.evals i).get]
  simpa only [List.append_nil,evaluationName,vals] using fields_get (ls := []) stem hv

theorem FreshVars.set (ha : FreshVars ls) (hi : i < as₀.length) :
    set (evaluationName i) (.field a₀) (ls ++ vals as₀) =
      some (ls ++ vals (as₀.set i a₀)) := by
  apply (ha.evals i).set
  simpa only [List.append_nil,evaluationName,vals] using fields_set (ls := []) (a₀ := a₀) stem hi

theorem init (h : Assets cs l n m es s.heap) (hs : s.vars = []) (hc : entry ∈ es) :
    Raw cs ctx 62 2600 s ((enumIdx entry.evals).map seed) (registers s [] (row l entry)) := by
  let state := fun i => registers s [] ((row l entry).take i)
  have h0 : state 0 = s := by simp only [state,registers,List.take_zero,List.nil_append,
    show vals [] = [] from rfl]; rw [←hs]
  have hend : state entry.evals.length = registers s [] (row l entry) := by
    rw [show entry.evals.length = (row l entry).length from row_size.symm]
    simp [state]
  suffices Raw cs ctx 62 2600 (state 0) ((enumIdx entry.evals).map seed)
      (state entry.evals.length) by rwa [h0,hend] at this
  apply Raw.enumerate state (by decide) entry.evals
  intro i w hw
  have hi := (List.getElem?_eq_some_iff.mp hw).choose
  have hrow := row_at (l := l) hw
  have he : state (i+1) = (state i).push (evaluationName i) (.field (scalar l w)) := by
    simp only [state,registers,State.push,List.take_add_one,hrow,Option.toList_some,
      List.nil_append,vals,fields_push,List.length_take,row_size,min_eq_left hi.le]
    rfl
  rw [he]
  exact Raw.init (by decide) ((h.cells entry hc _ (List.mem_of_getElem? hw)).read
    (s := state i) (D := 63) (by decide) (by decide))

#assert_axioms init [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
