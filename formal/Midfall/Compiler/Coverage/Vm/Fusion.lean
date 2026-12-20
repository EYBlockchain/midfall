import Midfall.Compiler.Coverage.Vm.Scaled

/-! The coefficient-fusion walk and fallback visitor succeed from every valid evaluator context, even after previous evaluations have populated the local caches. -/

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

theorem fusion_ok (hr : Reads c a d) (he : Term c e) :
    Total (Context c a d δ) (evaluateSumWithCoeffAndConst e) := by
  rw [evaluateSumWithCoeffAndConst]
  apply Total.observe
  intro ev _
  have ht := sum_terms ev.field he ev.field.one (ev.field.zero,[]) (by simp)
  dsimp only
  apply Total.ite
  · exact fun _ => .pure _
  intro _
  apply Total.ite
  case' ht => intro _; refine (scalar_ok _).bind fun _ => (init_ok _ _).bind fun _ => ?_
  case' hf => intro _
  all_goals
    refine (Total.pure _).bind ?_
    rintro ⟨ls,s⟩
    apply Total.bind
    · apply Total.fold
      intro pair hpair acc
      have hp := ht pair (List.mem_filter.mp hpair).1
      refine (scaled_ok hr hp pair.1).bind ?_
      rintro ⟨lines,v⟩
      rcases acc with ⟨_,_|_⟩
      · exact .pure _
      · exact (init_ok _ _).bind fun _ => .pure _
    rintro ⟨_,_|_⟩
    · exact (init_ok _ _).bind fun _ => .pure _
    · exact .pure _

theorem evaluate_ok (hr : Reads c a d) (he : Term c e) :
    Total (Context c a d δ) (evaluateExpression e) := by
  rw [evaluateExpression,QuotientEvaluator.evaluate]
  refine (fusion_ok hr he).bind ?_
  rintro (_|_)
  · exact basic_ok hr he
  · exact .pure _

theorem evaluateReset_ok (hr : Reads c a d) (he : Term c e) :
    Total (Context c a d δ) (evaluateAndReset e) :=
  reset_ok.bind fun _ => evaluate_ok hr he

end Callback

end Qvm

#assert_axioms Qvm.Callback.fusion_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.evaluate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.evaluateReset_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

