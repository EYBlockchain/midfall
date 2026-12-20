import Midfall.Compiler.Coverage.Flow.PcsSimEvalFold

/-! Unrolled evaluation reads the original cells and the same saved powers as the native fold. -/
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

theorem straight_step (h : Assets cs l n m es s.heap) (hi : 0 < i) (hc : es[i]? = some entry) :
    Raw cs ctx 62 2600 (registers s [] (prefixRows l n m es i)) (PcsCode.straight (i,entry))
      (registers s [] (prefixRows l n m es (i+1))) := by
  have hi' := (List.getElem?_eq_some_iff.mp hc).choose
  have hj := lt_of_lt_of_le hi' h.count
  have hc' := List.mem_of_getElem? hc
  have hl := (h.width entry hc').trans (h.length hi'.le).symm
  let state := mixing s [] (prefixRows l n m es i) (row l entry) (powTerm 2 i)
  have ht : Raw cs ctx 62 2600 (state 0) (PcsCode.straight (i,entry))
      (state entry.evals.length) := by
    apply Raw.enumerate state (by decide) entry.evals
    intro j wd hw
    have hu := (List.getElem?_eq_some_iff.mp hw).choose
    have he := (h.cells entry hc' _ (List.mem_of_getElem? hw)).read
      (s := state j) (ctx := ctx) (d := 2) (D := 61) (by decide) (by decide)
    exact mix_step h.refs.supply (by decide) FreshVars.nil (hl ▸ hu : j < (prefixRows l n m es i).length)
      (row_at hw) he (h.power (s := state j) hi hj (D := 60) (by decide) (by decide))
  rw [successor hc hj]
  have hend : state entry.evals.length = registers s []
      (combineRow (prefixRows l n m es i) (row l entry,powTerm 2 i)) := by
    change mixing _ _ _ _ _ _ = _
    rw [hl,mix_end (row_size.trans hl)]
  rw [hend,show state 0 = registers s [] (prefixRows l n m es i) from mix_zero] at ht
  exact ht

def result (l : Vm.Plan) (m : Nat) (es : List CommitmentEntry) :=
  (matrix l (weights 2 m) (es.map content)).toList

theorem result_size (h : Assets cs l n m (entry::es) α) :
    (result l m (entry::es)).length = n := by
  rw [result,← full,h.width entry List.mem_cons_self]
  exact h.length (Nat.le_refl _)

theorem straight (h : Assets cs l entry.evals.length m (entry::es) s.heap) (hs : s.vars = []) :
    Raw cs ctx 62 2600 s
      ((enumIdx entry.evals).map seed ++ ((enumIdx (entry::es)).drop 1).flatMap PcsCode.straight)
      (registers s [] (result l m (entry::es))) := by
  have hm := lt_of_lt_of_le (List.length_pos_of_mem (List.mem_cons_self (a := entry))) h.count
  have ht := Raw.enumDrop (cs := cs) (ctx := ctx) (d := 62) (k := 2600)
    (fun j => registers s [] (prefixRows l entry.evals.length m (entry::es) j))
    (body := PcsCode.straight) (by decide) (entry::es) (i := 1) (by simp)
    (fun _ hi _ he => straight_step h hi he)
  rw [first hm, full] at ht
  exact (init h hs List.mem_cons_self).append ht

#assert_axioms straight [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
