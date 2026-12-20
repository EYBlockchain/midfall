import Midfall.Compiler.Coverage.Vm.Scratch

/-! Context-preserving execution rules for the generator’s family emission monad. They track real evaluator state, generated lines and fold sites through every callback. -/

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

def Produces (P : Evaluator FrR → Prop) (x : FM FrR α) : Prop :=
  ∀ st, P st.ev → ∃ y t, x.run st = .ok (y,t) ∧ P t.ev

namespace Produces

variable {x : FM FrR α} {k : α → FM FrR β}

theorem bind (hx : Produces P x) (hf : ∀ y, Produces P (k y)) : Produces P (x >>= k) := by
  intro st hp
  obtain ⟨y,t,hy,ht⟩ := hx st hp
  obtain ⟨z,u,hz,hu⟩ := hf y t ht
  exact ⟨z,u,by rw [StateT.run_bind,hy]; exact hz,hu⟩

theorem pure (y : α) : Produces P (Pure.pure y) := fun st h => ⟨y,st,rfl,h⟩

theorem observe {k : FamilyState FrR → FM FrR α}
    (hf : ∀ st, P st.ev → Produces P (k st)) : Produces P (get >>= k) := by
  intro st hp
  exact hf st hp st hp

theorem lift {u : Except Fault α} {y : α} (h : u = .ok y)
    (hk : Produces P (k y)) : Produces P (liftF u >>= k) := by
  subst u
  exact hk

theorem run (hx : Total P x₀) : Produces P (evRun x₀) := by
  intro st hp
  obtain ⟨y,t,hy,ht⟩ := hx st.ev hp
  refine ⟨y,{st with ev := t},?_,ht⟩
  rw [evRun,StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [hy]
  rfl

theorem line (s : String) : Produces P (emit s) := fun _ hp => ⟨_,_,rfl,hp⟩
theorem lines (s : List String) : Produces P (emitAll s) := fun _ hp => ⟨_,_,rfl,hp⟩
theorem push (f : StructuredFold) (s : String) (p : FoldPos) :
    Produces P (pushFold f s p) := fun _ hp => ⟨_,_,rfl,hp⟩

theorem conditional {p : Prop} [Decidable p] {x y : FM FrR α}
    (ht : p → Produces P x) (hf : ¬p → Produces P y) :
    Produces P (if p then x else y) := by split; exact ht ‹_›; exact hf ‹_›

theorem map {f : α → FM FrR β} (hf : ∀ y ∈ xs, Produces P (f y)) :
    Produces P (xs.mapM f) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact .pure _
  | cons a xs ih =>
    rw [List.forall_mem_cons] at hf
    rw [List.mapM_cons]
    exact hf.1.bind (fun _ => (ih hf.2).bind fun _ => .pure _)

theorem fold {f : β → α → FM FrR β} {init : β}
    (hf : ∀ y ∈ xs, ∀ a, Produces P (f a y)) : Produces P (xs.foldlM f init) := by
  induction xs generalizing init with
  | nil => exact .pure _
  | cons a xs ih =>
    rw [List.forall_mem_cons] at hf
    rw [List.foldlM_cons]
    exact (hf.1 init).bind fun _ => ih hf.2

theorem result {x : FM FrR (Option (List String))}
    (hx : Produces P x) (h : P ev) :
    ∃ y sites t, runFamilyBlock ev x = .ok (y,sites,t) ∧ P t := by
  obtain ⟨y,st,hy,ht⟩ := hx ⟨ev,[],[]⟩ h
  exact ⟨y,st.sites,st.ev,by rw [runFamilyBlock,hy],ht⟩

end Produces

macro "push_lines" : tactic =>
  `(tactic| repeat first
    | refine (Produces.line _).bind fun _ => ?_
    | refine (Produces.lines _).bind fun _ => ?_
    | refine (Produces.push _ _ _).bind fun _ => ?_)

end Callback

end Qvm

#assert_axioms Qvm.Callback.Produces.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.pure [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.lift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.conditional [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Produces.result [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

