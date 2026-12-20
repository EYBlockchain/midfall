import Midfall.Compiler.Coverage.Vm.Table

/-! State discipline for the expression renderer. Names, local caches and power peephole bookkeeping are mutable. The circuit, field dictionary, metadata and column data are preserved by every operation. -/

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

structure Context (c : ConstraintSystem FrR) (a : ConstraintSystemMeta) (d : Data)
    (δ : FrR) (ev : Evaluator FrR) : Prop where
  cs : ev.cs = c
  meta_ : ev.meta_ = a
  «data» : ev.data = d
  field : ev.field = frFieldCtx δ

theorem initial (c : ConstraintSystem FrR) (a : ConstraintSystemMeta) (d : Data) (δ : FrR) :
    Context c a d δ (Evaluator.new (frFieldCtx δ) c a d) := ⟨rfl,rfl,rfl,rfl⟩

def Total (P : Evaluator FrR → Prop) (x : E FrR α) : Prop :=
  ∀ ev, P ev → ∃ y t, x.run ev = .ok (y,t) ∧ P t

theorem Total.bind (hx : Total P x₀) (hf : ∀ y, Total P (k₀ y)) :
    Total P (x₀ >>= k₀) := by
  intro ev hp
  obtain ⟨y,t,hy,ht⟩ := hx ev hp
  obtain ⟨z,u,hz,hu⟩ := hf y t ht
  exact ⟨z,u,by rw [StateT.run_bind,hy]; exact hz,hu⟩

theorem Total.pure (y : α) : Total P (Pure.pure y) := fun ev h => ⟨y,ev,rfl,h⟩

theorem Total.observe {k : Evaluator FrR → E FrR α}
    (hf : ∀ ev, P ev → Total P (k ev)) : Total P (get >>= k) := by
  intro ev hp
  exact hf ev hp ev hp

theorem Total.project {k : β → E FrR α} {f : Evaluator FrR → β}
    (hf : ∀ ev, P ev → Total P (k (f ev))) : Total P ((f <$> get) >>= k) := by
  intro ev hp
  exact hf ev hp ev hp

theorem Total.inspect {k : Evaluator FrR → E FrR α}
    (hf : ∀ ev, P ev → ∃ y t, (k ev).run ev = .ok (y,t) ∧ P t) :
    Total P (get >>= k) := by
  intro ev hp
  exact hf ev hp

theorem Total.lift {x : Except Fault α} {y : α} (h : x = .ok y) : Total P (StateT.lift x) := by
  subst x
  exact fun ev h => ⟨y,ev,rfl,h⟩

theorem Total.modify {f : Evaluator FrR → Evaluator FrR}
    (hf : ∀ ev, P ev → P (f ev)) : Total P (_root_.modify f) :=
  fun ev h => ⟨(),_,rfl,hf ev h⟩

theorem Total.expect {x : Option α} (h : ∃ y, x = some y) (line : Nat) (msg : String) :
    Total P (expectOpt x line msg) := by
  obtain ⟨y,rfl⟩ := h
  exact Total.pure _

theorem Total.ite {p : Prop} [Decidable p] {x y : E FrR α}
    (ht : p → Total P x) (hf : ¬p → Total P y) : Total P (if p then x else y) := by
  split
  · exact ht ‹_›
  · exact hf ‹_›

theorem Total.map {f : α → E FrR β} (hf : ∀ y ∈ xs, Total P (f y)) :
    Total P (xs.mapM f) := by
  induction xs with
  | nil => rw [List.mapM_nil]; exact .pure _
  | cons a xs ih =>
    rw [List.forall_mem_cons] at hf
    rw [List.mapM_cons]
    exact hf.1.bind (fun _ => (ih hf.2).bind fun _ => .pure _)

theorem Total.fold {f : β → α → E FrR β} {init : β}
    (hf : ∀ y ∈ xs, ∀ a, Total P (f a y)) : Total P (xs.foldlM f init) := by
  induction xs generalizing init with
  | nil => exact .pure _
  | cons a xs ih =>
    rw [List.forall_mem_cons] at hf
    rw [List.foldlM_cons]
    exact (hf.1 init).bind fun _ => ih hf.2

theorem next_ok : Total (Context c a d δ) nextVar := by
  intro ev h
  exact ⟨_,_,rfl,h.cs,h.meta_,h.data,h.field⟩

theorem reset_ok : Total (Context c a d δ) reset := by
  intro ev h
  exact ⟨_,_,rfl,h.cs,h.meta_,h.data,h.field⟩

theorem fresh_ok (s : String) : Total (Context c a d δ) (freshLet s) :=
  next_ok.bind (fun _ => .pure _)

theorem init_ok (s : String) (name : Option String) :
    Total (Context c a d δ) (initVar s name) := by
  rw [initVar]
  apply Total.observe
  intro ev _
  split
  · exact .pure _
  · cases name <;> intro es hs <;> exact ⟨_,_,rfl,hs.cs,hs.meta_,hs.data,hs.field⟩

theorem scalar_ok (v : FrR) : Total (Context c a d δ) (feToU256String v) := by
  rw [feToU256String]
  apply Total.project
  intro ev h
  exact (Total.lift (by rw [h.field,scalar])).bind (fun _ => .pure _)

theorem delta_ok : Total (Context c a d δ) frDeltaLiteral := by
  rw [frDeltaLiteral]
  exact Total.observe (fun ev _ => scalar_ok ev.field.delta)

end Callback

end Qvm

#assert_axioms Qvm.Callback.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.bind [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.pure [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.observe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.project [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.inspect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.lift [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.modify [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.expect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.ite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Total.fold [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.next_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.reset_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.fresh_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.init_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.scalar_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.delta_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

