import Midfall.Compiler.Coverage.Vm.Compress

/-! Totality of the optional prefix optimization over parallel lookup inputs. If no tail-pointer sequence is present the evaluator returns a successful fallback. -/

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

theorem shared_ok {inputs : List (List (Expression FrR))} (hr : Reads c a d)
    (he : ∀ es ∈ inputs, ∀ e ∈ es, Term c e) (s β m : String) :
    Total (Context c a d δ) (lookupSharedPrefixFPlusBeta inputs s β m) := by
  rw [lookupSharedPrefixFPlusBeta]
  split
  · exact .pure _
  split
  · exact .pure _
  rename_i first hfirst
  have hf := he first (List.mem_of_mem_head? hfirst)
  split
  · exact .pure _
  dsimp only
  split
  · exact .pure _
  split
  · exact .pure _
  split
  case' h_1 => refine (Total.pure _).bind ?_
  case' h_2 => refine (pointer_ok _).bind ?_
  all_goals
    rintro (_|base)
    · exact .pure _
    apply Total.bind
    · apply Total.map
      rintro ⟨xs,i⟩ _
      split
      · exact (Total.pure _).bind fun _ => .pure _
      · exact (pointer_ok _).bind fun _ => .pure _
    intro adjacent
    split
    · exact .pure _
    refine (compress_ok hr (fun e h => hf e (List.mem_of_mem_take h)) s).bind ?_
    rintro ⟨ls,t⟩
    exact (fresh_ok _).bind fun _ => .pure _

end Callback

end Qvm

#assert_axioms Qvm.Callback.shared_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

