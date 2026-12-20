import Midfall.Compiler.Coverage.Schedule.Visitor

/-! Alignment of the emitted gate computations, selector positions, lookup origin table and scheduled identities. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Qvm Qvm.Callback

namespace Schedule

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {δ : FrR} {a : ConstraintSystemMeta} {d : Data} {m : VerifierMemoryLayout}
  {x : Halo2VerifyingKey} {c : ConstraintSystem FrR}
  {k j n b : Nat} {cs : Array Nat}
  {g : Gate FrR} {e : Expression FrR} {parts : QuotientIdentityParts}


variable {α β ε : Type} {xs : List α} {ys : List β} {p : Except ε α}
  {g' : α → Except ε β} {items : List (GateComputation FrR)} {ev : Evaluator FrR}

def Can (p : Except ε α) : Prop := ∃ y, p = .ok y

theorem Can.fixed {y : α} (h : p = .ok y) (hk : Can (g' y)) :
    Can (p >>= g') := by rw [h]; exact hk

theorem Can.next (h : Can p) (hk : ∀ y, p = .ok y → Can (g' y)) :
    Can (p >>= g') := by obtain ⟨_,hy⟩ := h; exact fixed hy (hk _ hy)

theorem Can.map (h : ∀ x ∈ xs, Can (g' x)) : Can (xs.mapM g') := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    obtain ⟨y,hy⟩ := h x (by simp)
    obtain ⟨ys,hys⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    exact fixed hy (fixed hys ⟨_,rfl⟩)

theorem position {i : Nat} {xs : List Nat} (h : i ∈ xs) :
    ∃ j, positionOf xs i = some j := by
  suffices ∀ n, ∃ j, positionOf.go xs i n = some j from this 0
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    intro n
    rw [positionOf.go]
    split
    · exact ⟨_,rfl⟩
    · rename_i hne
      exact ih ((List.mem_cons.mp h).resolve_left (fun hi => hne (beq_iff_eq.mpr hi.symm))) _

theorem origins (s : Streams) :
    (Descriptor.lookupOrigins s.chunks).length = s.identities.lookup := by
  rw [Descriptor.lookupOrigins,List.length_flatMap]
  simp only [List.length_replicate]
  have he := congrArg (List.map (fun i => i + 2)) (List.zipIdx_map_fst 0 s.chunks)
  rw [List.map_map] at he
  exact (congrArg List.sum he).trans (List.sum_eq_foldl ..)

structure Aligned (v : Key) (rows : Gates) (items : List (GateComputation FrR)) : Prop where
  length : items.length = rows.length
  bound : ∀ t ∈ items, ∀ i, t.simpleSelectorIndex = some i → i ∈ sortedNats (columns v)

theorem align_from {source : Vm.Frame} (hs : Stream v source rows)
    (hv : evRunOn gateComputationsTagged
       (Evaluator.new (frFieldCtx δ) (Diagnostics.cs v.cs) f.meta_ f.data) = .ok (items,ev)) :
    Aligned v rows items := by
  have hl : items.map (·.simpleSelectorIndex) = rows.map Prod.fst := by
    have h := hs.direct
    rw [← Diagnostics.compile] at h
    exact (Diagnostics.gate_visit hv).2.trans (Trace.labels h).symm
  refine ⟨by simpa using congrArg List.length hl,?_⟩
  intro t ht i hi
  have hm : some i ∈ items.map (·.simpleSelectorIndex) := List.mem_map.mpr ⟨_,ht,hi⟩
  rw [hl] at hm
  obtain ⟨u,hu,he⟩ := List.mem_map.mp hm
  simpa only [sortedNats,List.mem_mergeSort] using hs.targets _ hu _ he

theorem align (hs : Stream v f rows)
    (hv : evRunOn gateComputationsTagged
       (Evaluator.new (frFieldCtx δ) (Diagnostics.cs v.cs) f.meta_ f.data) = .ok (items,ev)) :
    Aligned v rows items := align_from hs hv

end Schedule


#assert_axioms Schedule.Can.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.Can.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.Can.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.position [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.origins [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.align_from [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.align [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
