import Midfall.Compiler.Coverage.Flow.PcsTypeWalk

/-! Bounded loops and challenge truncation preserve lexical scope. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Ctx Names prototypes expressionAllowance)
open Source (Body)
open GenAst GenAstPcs

namespace PcsTyping

set_option maxRecDepth 32768
set_option maxHeartbeats 590000

open Syntax.Typing (Name atom main common line expr seq region region_eq seq_append)
open PcsCode (numbered)
open PcsText (Readable stems stem)
variable {s t u : String} {b c : Body} {x y z : E} {γ : Ctx}
    {n i j k p d ar : Nat} {sets : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {e f g : Env} {v : Pool}

theorem increment (hs : s ∈ e.fixed) (ht : s ≠ "vk" ∧ s ≠ "quotientEvaluator")
    (hn : n < 2^256) : Step d e [yset s (yop Op.add [yvar s,ylit n])] e :=
  Step.assign (.fix hs) ht
    (op21 (by decide) rfl (fixed (by decide) hs) (number (by decide) hn))

theorem loop (hs : Static e.fixed "i") (hi : i < 2^256) (hn : n < 2^256)
    (hb : Step d (e.add "i") b f) :
    Step (d+1) e [yfor [ylet "i" (ylit i)] (yop Op.lt [yvar "i",ylit n])
      [yset "i" (yop Op.add [yvar "i",ylit 1])] b] e := by
  have hx : "i" ∈ (e.add "i").fixed := List.mem_cons_self
  exact Step.loop (Step.bind hs (number (by decide) hi))
    (op21 (by decide) rfl (fixed (by decide) hx) (number (by decide) hn))
    (increment hx (by decide) (by decide)) hb

theorem mask (hd : d < 64) : Check e d 1 truncMaskExpr := by
  rw [PcsText.mask_eq]
  exact number hd (by decide)

def powersHead := Env.start.add "x1"
def powersOuter := (powersHead.add "acc").add "p"
def powersInner := powersOuter.add "i"

theorem powers_head :
    Step 61 Env.start [ylet "x1" (yop Op.mload [yvar "X1_MPTR"]),
      yexpr (yop Op.mstore [yvar "X1_POWERS_MPTR",ylit 1])] powersHead := by
  refine Step.cons (Step.bind (by decide +kernel) ?_) (Step.run ?_)
  · exact op11 (by decide) rfl (constant (by decide) (by decide +kernel))
  · exact op20 (by decide) rfl (constant (by decide) (by decide +kernel))
      (number (by decide) (by decide))

theorem power_body (tr : Bool) :
    Step 60 powersInner
      [yset "p" (yop Op.add [yvar "p",ylit wordBytes]),
       yset "acc" (yop Op.mulmod [yvar "acc",yvar "x1",yvar "r"]),
       yexpr (yop Op.mstore [yvar "p",
         if tr then yop Op.and [yvar "acc",truncMaskExpr] else yvar "acc"])] powersInner := by
  refine Step.cons (increment (by decide) (by decide) (by decide))
    (Step.cons (Step.assign (.fix (by decide)) (by decide) ?_) (Step.run ?_))
  · exact op31 (by decide) rfl (fixed (by decide) (by decide))
      (fixed (by decide) (by decide)) (outer (by decide) (by decide))
  · refine op20 (by decide) rfl (fixed (by decide) (by decide)) ?_
    split
    · exact op21 (by decide) rfl (fixed (by decide) (by decide)) (mask (by decide))
    · exact fixed (by decide) (by decide)

theorem powers (hn : n ≤ 2000) (tr : Bool) :
    region 62 table main (pcsBlock2Ast n tr) = true := by
  unfold pcsBlock2Ast
  split
  · apply Step.main (e := powersOuter)
    refine powers_head.append (Step.cons (Step.bind (by decide +kernel) (number (by decide) (by decide)))
      (Step.cons (Step.bind (by decide +kernel) (constant (by decide) (by decide +kernel))) ?_))
    exact loop (by decide +kernel) (by decide) (by omega) (power_body tr)
  · rw [List.append_nil]
    exact powers_head.main

#assert_axioms powers [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
