import Midfall.Compiler.Coverage.Flow.GuardLookup

/-! Totality of verifier family folds including trash constraints. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Guards

open Direct.Structured
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {I : Inputs} {δ : Fr r}


variable {α β : Type}
def Produces (e : Except Fault α) := ∃ z, e = .ok z

theorem Produces.bind {e : Except Fault α} {f : α → Except Fault β}
    (h : Produces e) (k : ∀ a, Produces (f a)) : Produces (e >>= f) := by
  obtain ⟨z,rfl⟩ := h
  exact k z

theorem Produces.mapM {xs : List α} {f : α → Except Fault β}
    (h : ∀ x ∈ xs, Produces (f x)) : Produces (xs.mapM f) := by
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (h x List.mem_cons_self).bind
    intro _
    exact (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))).bind (fun _ => ⟨_,rfl⟩)

theorem Produces.foldlM {xs : List α} {f : β → α → Except Fault β}
    (h : ∀ x ∈ xs, ∀ b, Produces (f b x)) (a : β) : Produces (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    rw [List.foldlM_cons]
    exact (h x List.mem_cons_self a).bind (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem Produces.loop {xs : List α} {f : α → β → Except Fault (ForInStep β)} (a : β)
    (h : ∀ x ∈ xs, ∀ b, Produces (f x b)) : Produces (forIn xs a f) := by
  induction xs generalizing a with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply (h x List.mem_cons_self a).bind
    intro step
    cases step with
    | done => exact ⟨_,rfl⟩
    | yield a => exact ih a (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem Reader.trashTerms (h : Reader v B) (hc : Circuit v n) {x : TrashArgument (Fr r)}
    (hx : x ∈ v.cs.trashcans.toList) (ev : Trash.Eval Vm.Term) :
    Produces (trashTerms (values v B) B.input.trash ev x) := by
  obtain ⟨hs,hr⟩ := trash_nodes hc hx
  unfold Direct.Structured.trashTerms
  dsimp only
  refine Produces.bind (Produces.foldlM ?_ _) ?_
  · intro e he b
    obtain ⟨z,hz,_⟩ := h.expr (hr _ he)
    unfold values; rw [hz]
    exact ⟨_,rfl⟩
  · intro _
    obtain ⟨z,hz,_⟩ := h.expr hs
    unfold values; rw [hz]
    exact ⟨_,rfl⟩

theorem Reader.trashList (h : Reader v B) (hc : Circuit v n) :
    Produces (trashList (values v B) B.input
      (B.input.te.toList.zip v.cs.trashcans.toList) #[]) := by
  unfold Direct.Structured.trashList
  apply Produces.foldlM
  intro p hp _
  exact (h.trashTerms hc (List.of_mem_zip hp).2 p.1).bind (fun _ => ⟨_,rfl⟩)

#assert_axioms Reader.trashList [propext, Classical.choice, Quot.sound] native []

end Guards

end Midfall.CheckedGenerator.Coverage.Flow
