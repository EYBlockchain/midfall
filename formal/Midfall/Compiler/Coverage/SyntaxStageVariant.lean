import Midfall.Compiler.Coverage.SyntaxStageLengths
import Midfall.Compiler.Coverage.Vm.StorageAssembly

/-! Separate the three numerator variants from the common guards and linearization. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)


def selected (B : Bundle) : Decider.Variant → Source.Body
  | .literal => Solidity.closed B.base (Solidity.numerator B.base)
  | .optimized d body => Optimized.program d body
  | .pinned ext pin _ => Evaluator.caller B.base.output.out.plan ext (some pin)

def wantsPin (v : Decider.Variant) (xs : Vars) : Prop :=
  v.pin.isSome = true → "quotientEvaluator" ∈ keys xs

theorem variantParts (gi : DeciderRequest.Model) (B : Bundle) (v : Decider.Variant) :
    v.code gi B = Direct.Structured.guardBody B.pieces ++
      (selected B v ++ Solidity.linearPart gi B.base) := by
  cases v <;> rfl

theorem selectedLength (B : Bundle) (v : Decider.Variant) :
    (selected B v).length ≤ 3 := by
  cases v with
  | pinned | optimized => apply of_decide_eq_true; kernel_rfl
  | literal =>
    rw [selected,Solidity.closed,inlineLength]
    cases B.base with
    | direct => apply of_decide_eq_true; kernel_rfl
    | qvm o =>
      simp only [Solidity.numerator,Solidity.vmNumerator,emitQuotientHelpersAt,List.length_append]
      split <;> split <;> apply of_decide_eq_true <;> kernel_rfl

theorem variantLength (gi : DeciderRequest.Model) (B : Bundle) (v : Decider.Variant) :
    (v.code gi B).length ≤ 5 := by
  rw [variantParts,List.length_append,List.length_append]
  have hl : (Solidity.linearPart gi B.base).length = 1 := by
    simp only [Solidity.linearPart,Solidity.closed,inlineLength]
    rfl
  have hg : (Direct.Structured.guardBody B.pieces).length = 1 := rfl
  have hs := selectedLength B v
  omega

def AllowedNumerator (B : Bundle) (v : Decider.Variant) (whole : Source.Body) : Prop :=
  ∀ {xs heap}, ongoing B xs heap → wantsPin v xs →
    Runs (image B) boundary (funs whole) xs heap (selected B v) (Same xs) 1600000

theorem Assembly.guardsAccess (h : Assembly q t gi b cs cfg B) :
    Runs key boundary fs xs heap (Direct.Structured.guardBody B.pieces)
      (Exact xs heap) 20000 :=
  (Permission.DirectPass.guardAccess h.writes_storage h.vk_floor h.writes_suitable).cost
    (by have := h.guards_count; omega)

#assert_axioms variantParts [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectedLength [propext, Classical.choice, Quot.sound] native []
#assert_axioms variantLength [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.guardsAccess [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
