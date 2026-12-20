import Midfall.Compiler.Coverage.Vm.Fusion

/-! Compression supports empty lists and arbitrary challenge variables. Pointer inspection is optional even on expressions with no memory representation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Callback

open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b k : Nat} {cs : Array Nat}
  {l : LogupBatchedArgument FrR} {chunk : LogupChunkedArgument FrR}
  {ev : Evaluator FrR} {a : ConstraintSystemMeta} {d : Data} {δ : FrR}

variable {c : ConstraintSystem FrR} {e : Expression FrR} {f : Vm.Frame}
  {m : VerifierMemoryLayout} {x : Halo2VerifyingKey} {q : Column}
  {y z : Expression FrR} {term : FrR}
  {α β γ : Type} {i : Nat} {r₀ : Int}
variable {P : Evaluator FrR → Prop} {t : Evaluator FrR} {x₀ : E FrR α}
  {k₀ : α → E FrR β} {es : List (Expression FrR)} {xs : List α}

theorem compress_ok (hr : Reads c a d) (he : ∀ x ∈ es, Term c x) (s : String) :
    Total (Context c a d δ) (compressExpressions es s) := by
  rw [compressExpressions]
  apply Total.bind
  · apply Total.fold
    intro x hx _
    exact (evaluate_ok hr (he x hx)).bind fun _ => next_ok.bind fun _ => .pure _
  rintro ⟨_,_|_⟩
  · exact next_ok.bind fun _ => .pure _
  · exact .pure _

theorem compressTheta_ok (hr : Reads c a d) (he : ∀ x ∈ es, Term c x) :
    Total (Context c a d δ) (compressExpressionsWithTheta es) := by
  rw [compressExpressionsWithTheta]
  apply Total.ite
  · exact fun _ => init_ok _ _
  · exact fun _ => next_ok.bind fun s => (compress_ok hr he s).bind fun _ => .pure _

theorem pointer_ok (e : Expression FrR) :
    Total P (expressionMemoryPtr e) := by
  rw [expressionMemoryPtr]
  apply Total.observe
  intro ev _
  lift_lets
  intro k
  have hk : ∀ x, Total P (k x) := by
    intro w
    unfold k
    split
    · exact .pure _
    · split
      · exact .pure _
      · split
        · split <;> exact .pure _
        · exact .pure _
  split <;> first | exact (Total.pure _).bind hk | split <;> exact (Total.pure _).bind hk

end Callback

end Qvm

#assert_axioms Qvm.Callback.compress_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.compressTheta_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.pointer_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

