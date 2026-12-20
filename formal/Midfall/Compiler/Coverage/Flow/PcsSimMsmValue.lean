import Midfall.Compiler.Coverage.Flow.PcsSimMsmDot
import Midfall.Compiler.Coverage.Flow.PcsSimMsmPowers

/-! Execute one product-accumulation step while preserving the power bank. -/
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


namespace Fused

noncomputable section

open Opening (x3At x4At fullPower powTerm qAt weights qTerms dot vTerm Row Point unitPoint scaled)
open Interpolation (unit_left unit_right)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β γ : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}



variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}
def equipped (l : Vm.Plan) (n : Nat) (s : State) (a : Vm.Term) : State :=
  (stage l s n).push "v" (.field a)

def partialSum (l : Vm.Plan) (n : Nat) (s : State) (i : Nat) :=
  equipped l n s (subtotal i)

theorem equipped_get (hx : x ≠ "v") :
    get x (equipped l n s a₀).vars = get x (active l n n) := by
  rw [equipped,State.push,get,ite_eq_right (Ne.symm hx)]
  rfl

theorem equipped_power (hp : 0 < i) (hi : i ≤ n) :
    get (numbered "x4_pow_" i) (equipped l n s a₀).vars = some (.field (powTerm 3 i)) := by
  rw [equipped_get (numbered_static pow_stem (by decide +kernel) _)]
  exact bank_get hp hi

theorem equipped_modulus : get "r" (equipped l n s a₀).vars = some R := by
  rw [equipped_get (by decide)]; exact active_modulus

theorem declare (h : Literals cs l) (hq : Queries ctx l n) (hn : 0 < n) :
    Raw cs ctx 62 2600 (stage l s n) [ylet "v" (yop Op.calldataload [yvar "Q_EVAL_CPTR"])]
      (partialSum l n s 1) := by
  have he : get "Q_EVAL_CPTR" (stage l s n).vars = some (.literal l.proofLayout.qEvalCptr) :=
    active_get (by decide +kernel : stem "Q_EVAL_CPTR" ∉ stems)
  rw [partialSum,subtotal_first]
  exact Raw.init (v := .field (qAt 0)) (by decide)
    (Read.data (by decide)
      (Read.localAt (by decide) (D := 63) (by decide) h.supply (by decide +kernel) he)
      rfl (hq.first hn).1 (hq.first hn).2)

def accumulate (i : Nat) (eval : E) :=
  yset "v" (yop Op.addmod [yvar "v",
    yop Op.mulmod [eval,yvar (numbered "x4_pow_" i),yvar "r"],yvar "r"])

theorem add (h : Literals cs l) (hp : 0 < i) (hi : i ≤ n)
    (he : Read ctx 2 (equipped l n s a₀) (slot cs 62 e) (.field b₀)) :
    Raw cs ctx 62 2600 (equipped l n s a₀) [accumulate i e]
      (equipped l n s (plus a₀ (times b₀ (powTerm 3 i)))) := by
  have ht := equipped_modulus (l := l) (s := s) (a₀ := a₀) (n := n)
  have hv : Read ctx 1 (equipped l n s a₀) (slot cs 63 (yvar "v")) (.field a₀) :=
    Read.latest (by decide) (by decide) h.supply (by decide +kernel)
  have hx : Read ctx 2 (equipped l n s a₀)
      (slot cs 62 (yvar (numbered "x4_pow_" i))) (.field (powTerm 3 i)) :=
    Read.localAt (by decide) (by decide) h.supply (PcsText.suffix_atom pow_stem _) (equipped_power hp hi)
  exact Raw.assign (by decide)
    (Read.addition (by decide) (by decide) h.supply ht hv.scalar
      (Read.product (by decide) (by decide) h.supply ht he.scalar hx.scalar).scalar) set_head

#assert_axioms equipped_power [propext, Classical.choice, Quot.sound] native []
#assert_axioms declare [propext, Classical.choice, Quot.sound] native []
#assert_axioms add [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
