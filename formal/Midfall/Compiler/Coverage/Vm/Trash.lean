import Midfall.Compiler.Coverage.Vm.Sources

/-! The complete trash loop emitter succeeds on arbitrary scratch addresses and arbitrary structured folds. The proof includes every evaluator cache reset and result index. -/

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

theorem Produces.empty : Produces P (modify fun st => {st with block := []}) :=
  fun _ hp => ⟨_,_,rfl,hp⟩

theorem trash (h : Initial v n b cs) (hs : Sources v.cs a d) (f : StructuredFold) (base : Nat) :
    Produces (Context v.cs a d δ) (structuredTrashLoopBlock f base) := by
  rw [structuredTrashLoopBlock]
  refine Produces.empty.bind fun _ => ?_
  apply Produces.observe
  intro st0 h0
  apply Produces.conditional
  · exact fun _ => .pure _
  intro _
  push_lines
  apply Produces.bind
  · apply Produces.map
    rintro ⟨arg,i⟩ hx
    rw [h0.cs] at hx
    obtain ⟨ht,hc⟩ := trash_terms h.key.terms (q := arg) (List.fst_mem_of_mem_zipIdx hx)
    push_lines
    refine (Produces.run reset_ok).bind fun _ => ?_
    refine (Produces.run (compress_ok hs.reads hc _)).bind ?_
    rintro ⟨ls,s⟩
    push_lines
    refine (Produces.run (evaluate_ok hs.reads ht)).bind ?_
    rintro ⟨ls',s'⟩
    push_lines
    apply Produces.observe
    intro st hv
    have hi : i < st.ev.data.trashcanEvals.length := by
      rw [hv.data,hs.trash]
      exact idx hx
    refine Produces.lift (indexed hi _ _) ?_
    push_lines
    exact Produces.line _
  intro _
  push_lines
  exact Produces.observe fun _ _ => .pure _

end Callback

end Qvm

#assert_axioms Qvm.Callback.Produces.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.trash [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

