import Midfall.Compiler.Coverage.Flow.PcsSimEvalLoop

/-! Rolled evaluation initializes both pointers at the second row and consumes every remaining row. -/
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

def prelude (p n : Nat) : Body :=
  [ylet "pow_p" (yop .add [yvar "X1_POWERS_MPTR",ylit wordBytes]),
   ylet "eval_p" (yop .add [ylit p,ylit (n * wordBytes)])]

theorem Rolled.start (h : Rolled cs l entry.evals.length m p (entry::es) s) :
    Raw cs ctx 62 2600 (registers s [] (row l entry)) (prelude p entry.evals.length)
      (current l p entry.evals.length m (entry::es) s 1) := by
  have hm := lt_of_lt_of_le (List.length_pos_of_mem (List.mem_cons_self (a := entry))) h.count
  rw [current,first hm,registers,registers,cursors,Nat.one_mul]
  exact Raw.cons (Raw.init (by decide) (Read.index (by decide) (D := 63)
      (by decide) h.refs.powers 1))
    (Raw.init (by decide) (Read.add (by decide)
      (Read.number (by decide) p) (Read.number (by decide) (entry.evals.length*wordBytes))))

theorem Rolled.done (h : Rolled cs l entry.evals.length m p (entry::es) s) (hs : s.vars = []) :
    Raw cs ctx 62 2600 s ((enumIdx entry.evals).map seed ++
      PcsCode.rolled p entry.evals.length (entry::es).length)
      (registers s (cursors l p entry.evals.length (entry::es).length) (result l m (entry::es))) := by
  have hi : 1 ≤ (entry::es).length := by simp
  have hl := (cur_size (p := p) h.toAssets hi).trans
    (cur_size (p := p) h.toAssets (Nat.le_refl _)).symm
  have hr := Raw.walk (d := 60) (ctx := ctx) h.refs.supply (h.count.trans h.limit) hi hl h.walk
  have ht := (init h.toAssets hs List.mem_cons_self).append (h.start.append hr)
  have he : current l p entry.evals.length m (entry::es) s (entry::es).length =
      registers s (cursors l p entry.evals.length (entry::es).length) (result l m (entry::es)) := by
    rw [current,full,result]
  rw [he] at ht
  exact ht

#assert_axioms Rolled.done [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
