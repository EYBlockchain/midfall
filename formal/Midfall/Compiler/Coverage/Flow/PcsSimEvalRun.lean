import Midfall.Compiler.Coverage.Flow.PcsSimEvalSeries

/-! Every generated evaluation block completes and leaves its native vector accessible. -/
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

theorem run (h : Input cs l out bs s) (hs : s.vars = []) (ht : s.table = []) :
    ∃ t, Series cs ctx s (slots out (tableBase l) bs) t ∧ Prefix l out bs s bs.length t := by
  apply iteration (Prefix l out bs s) bs (.start hs ht)
  intro i a hi t hp
  obtain ⟨entry,es,rfl,_⟩ := Pcs.Render.first_safe h.planned (List.mem_of_getElem? hi)
  have hj : i < out.pointSets.length := h.planned.groups.size ▸
    (List.getElem?_eq_some_iff.mp hi).choose
  have hr := List.getElem?_eq_getElem hj
  have hw := (h.planned.groups.width h.planned.indexed hi hr List.mem_cons_self).2.1
  have ha := (h.frame (t := t) hp.change).assets hi hr
  have hh := h.evals.inside (offset_small hr)
  rw [← hw] at ha hh
  dsimp only
  rw [PcsCode.block3_eq]
  have hc (he : (qEvalStrategy (entry::es) == QEvalStrategy.rolled) = true) :
      (entry::es).length * entry.evals.length * 32 ≤ capacity out bs ∧
      Safe (tableBase l) (capacity out bs) ∧
      Separate l (powerCount bs) (entry::es) (tableBase l) (capacity out bs) := by
    rw [hw]
    exact ⟨Nat.mul_le_mul_right 32 (rolled_bound hi hr he),h.table,h.separate hi hr⟩
  obtain ⟨u,hu,hu'⟩ := complete (ctx := ctx) ha hp.vars hp.table hh hc
  exact ⟨u,hu,hp.next h hi hr hu'⟩

theorem Prefix.values (h : Prefix l out bs s bs.length t) (he : bs[i]? = some es) :
    Saved t.heap (baseAt l (offset out i)) (result l (powerCount bs) es) :=
  h.saved _ _ he (List.getElem?_eq_some_iff.mp he).choose

#assert_axioms run [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
