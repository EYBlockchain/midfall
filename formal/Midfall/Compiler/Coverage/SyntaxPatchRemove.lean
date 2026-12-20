import Midfall.Compiler.Coverage.SyntaxPatchForm
import Midfall.Compiler.Backend.Replace

/-! The old conditional adjustment is removed precisely at the empty-instance branch. This theorem is checked against the frozen source renderer. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Patch
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Backend.Text (Prefix matchHead replaceLoop replaceChars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {ds new xs ys rest tail : Chars} {n k m : Nat}


variable {ctx : PartialCtx}
def erase (xs ys : Chars) := Swap extraNode.toList [] xs ys

theorem erase.static (h : Safe extraNode.toList xs = true)
    (he : replaceChars extraNode.toList [] xs = ys) : erase xs ys := by
  rw [← he]
  exact Swap.segment (by decide +kernel) h

theorem erase.number (h : Far xs) : erase xs xs := by
  have eq : extraNode.toList = '\n' :: extraNode.toList.tail := by kernel_rfl
  rw [erase,eq]
  exact Swap.ignore h (Or.inr (Or.inr (Or.inr rfl)))

theorem removed (k n m w : Nat) :
    erase ((surface true).val.render k n m w) ((surface false).val.render k n m w) := by
  have dec := erase.number (Far.digits (by decide : 1 < 10) (by decide) k)
  have hex (i : Nat) := erase.number (Far.hex (i*32))
  rw [erase,Form.render,Form.render]
  refine Swap.compose ?_ (Swap.compose dec (Swap.compose ?_ (Swap.compose (hex w)
    (Swap.compose ?_ (Swap.compose (hex m) (Swap.compose ?_ (Swap.compose (hex n)
      (Swap.compose ?_ (Swap.compose (hex m) ?_)))))))))
  all_goals apply erase.static <;> kernel_rfl

theorem normalized (h : Envelope.Release ctx) :
    (unbumped ctx.numInstances (renderLagrange ctx)).toList =
      (surface false).val.render ctx.k ctx.numInstances ctx.numNegLagranges
        (ctx.numInstances+ctx.numNegLagranges) := by
  rw [unbumped]
  split
  · rename_i hz
    rw [Text.replace _ _ _ (by decide +kernel),
      (surface true).property h (beq_iff_eq.mpr hz),String.toList_empty]
    exact Swap.apply (removed _ _ _ _)
  · rename_i hz
    exact (surface false).property h (by simp [hz])

theorem repaired (h : Envelope.Release ctx) :
    (Weights.repair (unbumped ctx.numInstances (renderLagrange ctx))).toList =
      (patched false).render ctx.k ctx.numInstances ctx.numNegLagranges
        (ctx.numInstances+ctx.numNegLagranges) := by
  apply Chain.apply
  rw [normalized h]
  exact Form.chain (ready false) _ _ _ _

#assert_axioms removed [propext, Classical.choice, Quot.sound] native []
#assert_axioms normalized [propext, Classical.choice, Quot.sound] native []
#assert_axioms repaired [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Patch
