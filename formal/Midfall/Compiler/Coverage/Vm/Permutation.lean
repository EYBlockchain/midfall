import Midfall.Compiler.Coverage.Vm.Trash

/-! Every permutation-column read and sigma lookup is total. The structured permutation loop itself runs to completion with either fold mode. -/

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

theorem Produces.patch {f : FamilyState FrR → FamilyState FrR}
    (h : ∀ st, (f st).ev = st.ev) : Produces P (modify f) := by
  intro st hp
  exact ⟨(),f st,rfl,by rwa [h]⟩

theorem Produces.update {f : FamilyState FrR → FamilyState FrR} {k : Unit → FM FrR α}
    (h : ∀ st, (f st).ev = st.ev) (hf : ∀ y, Produces P (k y)) :
    Produces P (modify f >>= k) := (Produces.patch h).bind hf

macro "qvm_updates" : tactic =>
  `(tactic| repeat (apply Produces.update; · intro; rfl
                    intro _))

set_option maxHeartbeats 500000 in
theorem permutation (h : Initial v n b cs) (hs : Sources v.cs a d)
    (ptr : Nat) (f : StructuredFold) (base : Nat) :
    Produces (Context v.cs a d δ) (structuredPermutationLoopBlock ptr f base) := by
  rw [structuredPermutationLoopBlock]
  refine Produces.empty.bind fun _ => ?_
  apply Produces.observe
  intro st0 h0
  apply Produces.conditional
  · exact fun _ => .pure _
  intro _
  refine (Produces.run (scalar_ok _)).bind fun _ => ?_
  refine (Produces.run delta_ok).bind fun _ => ?_
  push_lines
  apply Produces.bind
  · apply Produces.map
    rintro ⟨col,i⟩ hx
    have hm : col ∈ a.permutationColumns := by rw [← h0.meta_]; exact List.fst_mem_of_mem_zipIdx hx
    obtain ⟨w,hw⟩ := hs.sigma col hm
    rw [hs.perm] at hm
    refine (Produces.run (evalAt_ok hs.reads (h.key.queries.permutation col hm))).bind fun _ => ?_
    apply Produces.observe
    intro st hv
    rw [hv.data,hw]
    exact Produces.lift (y := w) rfl (.pure _)
  intro pairs
  qvm_updates
  apply Produces.observe
  intro st1 h1
  qvm_updates
  apply Produces.conditional
  all_goals
    intro _
    push_lines
    exact Produces.observe fun _ _ => .pure _

end Callback

end Qvm

#assert_axioms Qvm.Callback.Produces.patch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.update [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.permutation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

