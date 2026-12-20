import Midfall.Compiler.Coverage.Flow.PcsSimInterpVars
import Midfall.Compiler.Coverage.Flow.PcsSimSlotArithmetic

/-! Read the shared challenges and calldata, and evaluate the final multiply-add of each reverse Horner step. -/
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

theorem atom_ref (rs : List Int) (r : Int) : Typing.atom (rotRef rs r) = true :=
  PcsText.suffix_atom rotStem _

theorem Active.at_ref (h : Active l rs v s) (ha : Supply Typing.common cs)
    (hd : d < 32) (hu : 0 < D) (hr : r₀' ∈ rs) :
    Read ctx d s (slot cs D (yvar (rotRef rs r₀'))) (.field (point l r₀')) :=
  Read.localAt hd hu ha (atom_ref ..) (h.pointAt hr)

theorem Active.challenge (h : Active l rs v s) (ha : Supply Typing.common cs)
    (hd : d < 32) (hu : 0 < D) :
    Read ctx d s (slot cs D (yvar "x3")) (.field (x3At l)) :=
  Read.localAt hd hu ha (by decide +kernel) (h.fixed_get (by decide +kernel))

theorem Active.diff (h : Active l rs v s) (ha : Supply Typing.common cs)
    (hr : r₀' ∈ rs) :
    Read ctx 0 s (slot cs 64 (subFrom (yvar "x3") (yvar (rotRef rs r₀'))))
      (.field (minus (x3At l) (point l r₀'))) :=
  Read.diff (by decide) (by decide) ha h.modulus
    (h.challenge ha (by decide) (by decide)).scalar (h.at_ref ha (by decide) (by decide) hr)

theorem Active.proof (h : Active l rs v s) (ha : Supply Typing.common cs)
    (hd : d+2 < 32) (hu : 0 < D)
    (hp : l.proofLayout.qEvalCptr + i*wordBytes < 2^256)
    (hc : ctx.calldata.lookup (l.proofLayout.qEvalCptr + i*wordBytes) = some (qAt i)) :
    Read ctx d s (slot cs (D+2) (PcsCode.proofEval i)) (.field (qAt i)) := by
  have he : get "Q_EVAL_CPTR" s.vars = some (.literal l.proofLayout.qEvalCptr) :=
    h.fixed_get (by decide +kernel)
  have he' := Read.localAt (s := s) (ctx := ctx) hd hu ha (by decide +kernel) he
  cases D with
  | zero => omega
  | succ =>
    exact Read.data (by omega)
      (Read.position (by omega) he' (Read.number hd (i*wordBytes))) rfl hp hc

theorem Active.shift (h : Active l rs v s) (ha : Supply Typing.common cs)
    (hv : v.value.canonical = some a₀) (he : get "eval" s.vars = some (.field b₀)) :
    Read ctx 0 s (slot cs 64 (yop Op.addmod [yop Op.mulmod [yvar "f_eval", yvar "x2", yvar "r"],
      yvar "eval",yvar "r"])) (.field (plus (times a₀ (x2At l)) b₀)) := by
  refine Read.addition (by decide) (by decide) ha h.modulus
    (Read.product (by decide) (by decide) ha h.modulus ?_ ?_).scalar ?_
  · exact ⟨v,Read.localAt (by decide) (by decide) ha (by decide +kernel)
      (h.fixed_get (by decide +kernel)),hv⟩
  · exact (Read.localAt (v := .field (x2At l)) (by decide) (by decide) ha (by decide +kernel)
      (h.fixed_get (by decide +kernel))).scalar
  · exact (Read.localAt (by decide) (by decide) ha (by decide +kernel) he).scalar

#assert_axioms Active.diff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Active.proof [propext, Classical.choice, Quot.sound] native []
#assert_axioms Active.shift [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
