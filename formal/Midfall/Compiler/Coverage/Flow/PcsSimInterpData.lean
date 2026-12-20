import Midfall.Compiler.Coverage.Flow.PcsSimInterpFinish

/-! Both sources of scalar evaluations remain available after the inverse call clears its scratch interval. -/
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
structure DataAt (cs : Source.Table) (ctx : Context) (l : Vm.Plan) (i k : Nat) (ts : List Vm.Term)
    (α : Opening.Heap) : Prop where
  refs : Literals cs l
  bound : l.proofLayout.qEvalCptr+i*wordBytes < 2^256
  qEval : ctx.calldata.lookup (l.proofLayout.qEvalCptr+i*wordBytes) = some (qAt i)
  safe : Safe (baseAt l k) (ts.length*32)
  saved : Evaluations.Saved α (baseAt l k) ts
  intact : Outside (baseAt l k) (ts.length*32) ctx.scratch 192

theorem DataAt.keep (h : DataAt cs ctx l i k ts α) (hw : Writes α β ctx.scratch 192) :
    DataAt cs ctx l i k ts β :=
  {h with saved := h.saved.keep hw h.intact}

theorem DataAt.eval (h : DataAt cs ctx l i k ts s.heap)
    (hd : d+2 < 32) (hu : 0 < D) (hx : ts[j]? = some a₀) :
    Read ctx d s (slot cs (D+2) (yop Op.mload [yop Op.add
      [yvar "Q_EVAL_SET_MPTR",ylit ((k+j)*wordBytes)]])) (.field a₀) := by
  have he : cellAt (pn l.memory.qEvalSetMptr) (k+j) = cellAt (baseAt l k) j := by
    unfold baseAt cellAt Evaluations.addr; omega
  have hs := cell_safe h.safe (List.getElem?_eq_some_iff.mp hx).choose
  exact Read.wordAt hd hu h.refs.evalSet (i := k+j) (he.symm ▸ hs)
    (he.symm ▸ h.saved _ _ hx)

theorem DataAt.proof (h : DataAt cs ctx l i k ts s.heap) (hw : Active l rs v s)
    (hd : d+2 < 32) (hu : 0 < D) :
    Read ctx d s (slot cs (D+2) (PcsCode.proofEval i)) (.field (qAt i)) :=
  hw.proof h.refs.supply hd hu h.bound h.qEval

#assert_axioms DataAt.keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms DataAt.eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms DataAt.proof [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
