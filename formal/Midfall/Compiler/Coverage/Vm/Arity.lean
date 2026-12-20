import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Stream
import Midfall.Compiler.VmCompile

/-! Synthetic arithmetic plans use all the native verifier’s lookup, permutation and trash widths. In particular the min in Vm.counts never drops a query. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}


theorem map_sizes {α β γ : Type} (f : α → Except Fault β) (g : β → γ)
    (xs : List α) (acc : Array β) (endp : Array γ)
    (h : mapExceptArray.go (fun a => do let t ← f a; Except.ok (g t))
        xs (acc.map g) = .ok endp) :
    ∃ out, mapExceptArray.go f xs acc = .ok out ∧ endp.toList = out.toList.map g := by
  induction xs generalizing acc with
  | nil =>
    have he : acc.map g = endp := Except.ok.inj h
    exact ⟨acc,rfl,by simp [← he]⟩
  | cons x xs ih =>
    rw [mapExceptArray.go] at h ⊢
    cases he : f x with
    | error e => simp [he,bind,Except.bind] at h
    | ok y =>
      simp only [he,bind,Except.bind] at h ⊢
      apply ih
      rw [Array.map_push]
      exact h

theorem native_chunks (h : Initial v n b cs) :
    ∃ ds, Direct.chunk v = .ok ds ∧ cs.toList = ds.toList.map LogupChunkedArgument.numChunks :=
  map_sizes (fun l : LogupBatchedArgument (Fr r) => l.chunkByDegree v.csDegree)
    _ v.cs.lookups.toList #[] cs (by rw [Array.map_empty]; exact h.mapped)

theorem zipped (ds : List (LogupChunkedArgument (Fr r))) :
    (((ds.map LogupChunkedArgument.numChunks).zip ds).map
      (fun x => min x.2.inputExpressionChunks.size x.1 + 2)) =
    ((ds.map LogupChunkedArgument.numChunks).map fun n => n+2) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,List.zip_cons_cons,List.map_cons,List.map_cons,ih]
    simp [LogupChunkedArgument.numChunks]

theorem perm_width (s : Nat) :
    (if s = 0 then 0 else 2) + (s-1) + min s (min s s) =
      (if s == 0 then 0 else 2 + (s-1) + s) := by
  cases s <;> simp

theorem arities (h : Initial v n b cs) (hl : l.meta_.protocol = (schedule v b cs).plan) :
    Vm.arities v l = true := by
  obtain ⟨ds,hd,hcs⟩ := native_chunks h
  simp only [Vm.arities,hd,decide_eq_true_eq,Vm.counts,Vm.declared,hl,
    Streams.plan,Streams.identities,← List.sum_eq_foldl,schedule,Permutation.numChunksOf,
    LoweringV3.if_list_isEmpty_divCeil,hcs,zipped,min_self]
  simp only [Array.length_toList]
  exact Prod.ext (by simpa using perm_width (Halo2.divCeil v.cs.permutation.columns.size
    (v.csDegree - 2))) rfl

end Emit

end Qvm

#assert_axioms Qvm.Emit.map_sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.native_chunks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.zipped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.perm_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.arities [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

