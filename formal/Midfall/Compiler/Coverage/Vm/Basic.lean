import Midfall.Compiler.Coverage.Vm.Leaf

/-! Preservation through the evaluator’s fifth-power recognition, including arbitrary helper mode. A successful peephole always selects a genuine supported subexpression. -/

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

theorem factors_ok (he : Term c e) : ∀ a ∈ collectProductFactors e, Term c a := by
  induction e with
  | product a b ih jh =>
    rw [Term] at he
    rw [collectProductFactors,List.forall_mem_append]
    exact ⟨ih he.1,jh he.2⟩
  | _ => exact List.forall_mem_singleton.mpr he

theorem factor (he : Term c e) (ev : Evaluator FrR) :
    ∃ o, (pow5BaseExpr e).run ev = .ok (o,ev) ∧ ∀ y, o = some y → Term c y := by
  rw [pow5BaseExpr,StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  split
  · exact ⟨none,rfl,by simp⟩
  · split
    · exact ⟨none,rfl,by simp⟩
    · split
      · exact ⟨none,rfl,by simp⟩
      · rename_i y hy
        split
        · refine ⟨some y,rfl,?_⟩
          intro z heq
          cases heq
          exact factors_ok he y (List.mem_of_mem_head? hy)
        · exact ⟨none,rfl,by simp⟩

theorem choose {k : Option (Expression FrR) → E FrR α}
    (he : Term c e) (hn : Total P (k none))
    (hs : ∀ y, Term c y → Total P (k (some y))) :
    Total P (pow5BaseExpr e >>= k) := by
  intro ev h
  obtain ⟨o,ho,hy⟩ := factor he ev
  have hk : Total P (k o) := by
    cases o with
    | none => exact hn
    | some y => exact hs y (hy y rfl)
  obtain ⟨z,t,hz,ht⟩ := hk ev h
  exact ⟨z,t,by rw [StateT.run_bind,ho]; exact hz,ht⟩

theorem power_flag :
    Total (Context c a d δ) (modify fun s => { s with pow5Used := true }) :=
  Total.modify fun _ h => ⟨h.cs,h.meta_,h.data,h.field⟩

theorem basic_ok (hr : Reads c a d) (he : Term c e) :
    Total (Context c a d δ) (evaluateBasic e) := by
  rw [evaluateBasic]
  apply choose he
  · exact basic_core_ok hr he
  · intro y hy
    refine (basic_core_ok hr hy).bind ?_
    rintro ⟨lines,base⟩
    exact power_flag.bind fun _ => (init_ok _ _).bind fun _ => .pure _

end Callback

end Qvm

#assert_axioms Qvm.Callback.factors_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.factor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.choose [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.power_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.basic_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

