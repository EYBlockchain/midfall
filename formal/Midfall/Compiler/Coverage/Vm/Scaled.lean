import Midfall.Compiler.Coverage.Vm.Basic

/-! Scalar multiplication of supported terms remains total, including products and the optional fifth-power peephole. -/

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

theorem scaled_ok (hr : Reads c a d) (he : Term c e) (coeff : FrR) :
    Total (Context c a d δ) (evaluateScaledTerm e coeff) := by
  rw [evaluateScaledTerm]
  apply Total.observe
  intro ev _
  apply choose he
  · dsimp only
    split
    · rename_i u v _
      rw [Term] at he
      refine (basic_ok hr he.1).bind ?_
      rintro ⟨ls,s⟩
      refine (basic_ok hr he.2).bind ?_
      rintro ⟨rs,t⟩
      apply Total.ite
      · exact fun _ => (init_ok _ _).bind fun _ => .pure _
      · intro _
        refine (scalar_ok coeff).bind fun _ => (init_ok _ _).bind ?_
        rintro ⟨_,_⟩
        exact (init_ok _ _).bind fun _ => .pure _
    · refine (basic_ok hr he).bind ?_
      rintro ⟨ls,s⟩
      apply Total.ite
      · exact fun _ => .pure _
      · intro _
        refine (scalar_ok coeff).bind fun _ => (init_ok _ _).bind ?_
        rintro ⟨_,_⟩
        exact (init_ok _ _).bind fun _ => .pure _
  · intro y hy
    refine (basic_core_ok hr hy).bind ?_
    rintro ⟨ls,s⟩
    refine power_flag.bind fun _ => (init_ok _ _).bind ?_
    rintro ⟨rs,t⟩
    apply Total.ite
    · exact fun _ => .pure _
    · intro _
      refine (scalar_ok coeff).bind fun _ => (init_ok _ _).bind ?_
      rintro ⟨_,_⟩
      exact (init_ok _ _).bind fun _ => .pure _

theorem sum_terms (field : FieldCtx FrR) (he : Term c e) (coeff : FrR)
    (acc : FrR × List (FrR × Expression FrR))
    (hacc : ∀ x ∈ acc.2, Term c x.2) :
    ∀ x ∈ (collectSumTerms field e coeff acc).2, Term c x.2 := by
  induction e generalizing coeff acc with
  | constant _ => cases acc; exact hacc
  | scaled _ _ ih | negated _ ih =>
    cases acc
    rw [collectSumTerms]
    exact ih he _ _ hacc
  | sum _ _ ih jh =>
    cases acc
    rw [collectSumTerms]
    exact jh he.2 _ _ (ih he.1 _ _ hacc)
  | _ =>
    cases acc
    rw [collectSumTerms]
    exact List.forall_mem_append.mpr ⟨hacc,List.forall_mem_singleton.mpr he⟩
    all_goals intros; contradiction

end Callback

end Qvm

#assert_axioms Qvm.Callback.scaled_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.sum_terms [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

