import Midfall.Compiler.Coverage.Vm.Context

/-! The column visitor, including permutation evaluations, current-row instances and selectors. Every read is justified by membership of the precise column/rotation pair. -/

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

theorem instance_ok (hr : Reads c a d)
    (hm : (i,r₀) ∈ c.instanceQueries.toList.map columnSite) :
    Total (Context c a d δ) (instanceEvalAt i r₀) := by
  rw [instanceEvalAt]
  apply Total.observe
  intro ev h
  rw [h.meta_,h.data]
  split
  · exact (Total.expect (hr.instance_ i r₀ hm ‹_›) _ _).bind (fun _ => .pure _)
  · exact .pure _

theorem evalAt_ok (hr : Reads c a d) (h : InPermutation c q) :
    Total (Context c a d δ) (evalAt q 0) := by
  rw [evalAt]
  apply Total.observe
  intro ev he
  rw [he.meta_,he.data]
  cases ht : q.columnType <;> simp only [InPermutation,classOf,ht] at h
  · exact (Total.expect (hr.advice _ _ h.2) _ _).bind (fun _ => .pure _)
  · apply Total.ite
    · intro _; exact .pure _
    · intro hn
      exact (Total.expect (hr.fixed _ _ h.2 (Bool.eq_false_of_ne_true ‹_›)) _ _).bind
        (fun _ => .pure _)
  · exact instance_ok hr h

theorem basic_core_ok (hr : Reads c a d) (he : Term c e) :
    Total (Context c a d δ) (evaluateBasicCore e) := by
  induction e with
  | selector | challenge => exact False.elim he
  | constant v =>
    rw [evaluateBasicCore,Expression.evaluate]
    exact (scalar_ok v).bind fun y => init_ok y none
  | «instance» q =>
    rw [evaluateBasicCore,Expression.evaluate]
    rw [Term] at he
    exact (instance_ok hr (site_mem he)).bind fun _ => init_ok _ _
  | advice q =>
    rw [evaluateBasicCore,Expression.evaluate]
    rw [Term] at he
    apply Total.observe
    intro ev h
    rw [h.data]
    exact (Total.expect (hr.advice _ _ (site_mem he.2)) _ _).bind fun _ => init_ok _ _
  | fixed q =>
    rw [evaluateBasicCore,Expression.evaluate]
    rw [Term] at he
    apply Total.observe
    intro ev h
    rw [h.meta_,h.data]
    apply Total.ite
    · intro _; exact init_ok _ _
    · intro hn
      have hx := hr.fixed _ _ (site_mem he) (Bool.eq_false_of_ne_true ‹_›)
      exact (Total.expect hx _ _).bind fun _ => init_ok _ _
  | negated e ih =>
    rw [evaluateBasicCore,Expression.evaluate]
    refine (ih he).bind ?_
    rintro ⟨a,b⟩
    exact (init_ok _ _).bind fun _ => .pure _
  | sum a b ih jh | product a b ih jh =>
    rw [Term] at he
    rw [evaluateBasicCore,Expression.evaluate]
    refine (ih he.1).bind ?_
    rintro ⟨a,b⟩
    refine (jh he.2).bind ?_
    rintro ⟨c,d⟩
    exact (init_ok _ _).bind fun _ => .pure _
  | scaled e a ih =>
    rw [evaluateBasicCore,Expression.evaluate]
    refine (ih he).bind ?_
    rintro ⟨b,c⟩
    refine (scalar_ok a).bind fun v => (init_ok v none).bind ?_
    rintro ⟨d,e⟩
    exact (init_ok _ _).bind fun _ => .pure _

end Callback

end Qvm

#assert_axioms Qvm.Callback.instance_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.evalAt_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.basic_core_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

