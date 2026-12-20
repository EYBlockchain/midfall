import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Link

/-! Specialize the original hybrid selection argument to the arithmetic fallback. The fallback has no interpreted family expressions, speculative callback selections or dead selector exponents. Its only non-arithmetic instructions are the two protocol markers and the row folds. -/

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

open Midfall.CheckedGenerator.Arithmetic (Op labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}


theorem labels_eq {F : Type} (c : ConstraintSystem F) :
    labels c = Diagnostics.cs c := rfl

theorem relative_eq (m : VerifierMemoryLayout) :
    Arithmetic.symbolic m = Vk.Relative.symbolic m := rfl

theorem data_ok (h : Initial v n b cs) (k : Nat) (x : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) :
    Arithmetic.data ((schedule v b cs).metadata.setNumPointSets k) x m =
      .ok (input (schedule v b cs) x (Arithmetic.symbolic m) k).data :=
  h.data_at x _ k

theorem no_callbacks (ids : List QuotientIdentity) :
    Trace.callbacks ids [] = [] ∧ Trace.gates ids [] = Trace.regular ids := by
  have he : Trace.picked ids [] = [] := by simp [Trace.picked]
  refine ⟨by simp [Trace.callbacks,he],?_⟩
  rw [Trace.gates,Trace.regular]
  have hm := congrArg (List.map QuotientProgramItem.identity) (List.zipIdx_map_fst 0 ids)
  rw [List.map_map] at hm
  refine Eq.trans (List.map_congr_left ?_) hm
  intro z _
  simp [Trace.decideItem,Trace.table,he]

def choice (a : ConstraintSystemMeta) (p : QuotientIdentityParts) :=
  arrange a p (foldPlan p)

theorem package_eq (a : ConstraintSystemMeta) (p : QuotientIdentityParts) :
    package a p 0 [] = choice a p := by
  have h := no_callbacks p.gates
  simp only [package,List.drop_zero,List.take_zero,h.1,h.2]
  rfl

theorem plan_ok (hf : Trace.Families a parts)
    (hp : Diagnostics.parts (frFieldCtx δ) v.cs a d = .ok parts) :
    plan (frFieldCtx δ) v.cs a d = .ok (choice a parts) := by
  unfold Diagnostics.parts at hp
  have hs := (Selector.typed hp).1
  have hv := Trace.validate hf 0 []
  rw [package_eq] at hv
  simp only [Arithmetic.plan,labels_eq,hp,hs,liftQVM,bind,Except.bind]
  change (match validateExecutionManifest (choice a parts) parts.allIdentities with
          | .error _ => panicF (siteQ 524 "quotient execution plan must preserve the identity stream")
          | .ok () => pure (choice a parts)) = _
  rw [hv]
  rfl

theorem compile_ok (hf : Trace.Families a parts)
    (hp : Diagnostics.parts (frFieldCtx δ) v.cs a d = .ok parts) :
    compile (frFieldCtx δ) v.cs a d = .ok (choice a parts,build (choice a parts)) := by
  rw [Arithmetic.compile,plan_ok hf hp]
  rfl

def markers (a : ConstraintSystemMeta) : List QuotientProgramItem :=
  (if a.numPermutationZs > 0 then [.nativePermutation] else []) ++
  (if a.numLookups > 0 then [.nativeLookup] else [])

theorem markers_length (a : ConstraintSystemMeta) : (markers a).length ≤ 2 := by
  rw [markers]; split_ifs <;> decide

theorem ranges (h : Counts (s.metadata.setNumPointSets k) parts) :
    (0 < s.sets ↔ parts.permutation ≠ []) ∧
    (0 < s.chunks.length ↔ parts.lookup ≠ []) ∧
    (0 < s.trash ↔ parts.trash ≠ []) := by
  rw [← List.length_pos_iff,← List.length_pos_iff,← List.length_pos_iff,
    h.permutation,h.lookup,h.trash]
  exact ⟨(Trace.permutation_pos s).symm,(Trace.lookup_pos s).symm,Iff.rfl⟩

structure Exact (a : ConstraintSystemMeta) (p : QuotientIdentityParts) : Prop where
  permutation : 0 < a.numPermutationZs ↔ p.permutation ≠ []
  lookup : 0 < a.numLookups ↔ p.lookup ≠ []
  trash : 0 < a.numTrashcans ↔ p.trash ≠ []

theorem exact_of (h : Counts (s.metadata.setNumPointSets k) parts) :
    Exact (s.metadata.setNumPointSets k) parts :=
  ⟨(ranges h).1,(ranges h).2.1,(ranges h).2.2⟩

theorem Exact.items (h : Exact a parts) :
    (choice a parts).items = Trace.regular parts.gates ++ markers a := by
  have hp : Trace.permutation a parts =
      (if a.numPermutationZs > 0 then [QuotientProgramItem.nativePermutation] else []) := by
    rw [Trace.permutation]
    split
    · rfl
    · rename_i hn
      have hz := not_not.mp (mt h.permutation.mpr hn)
      rw [hz]; rfl
  have hl : Trace.lookup a parts =
      (if a.numLookups > 0 then [QuotientProgramItem.nativeLookup] else []) := by
    rw [Trace.lookup]
    split
    · rfl
    · rename_i hn
      have hz := not_not.mp (mt h.lookup.mpr hn)
      rw [hz]; rfl
  have ht : Trace.trash a parts = [] := by
    rw [Trace.trash]
    split
    · rfl
    · rename_i hn
      have hz := not_not.mp (mt h.trash.mpr hn)
      rw [hz]; rfl
  change Trace.regular parts.gates ++ Trace.permutation a parts ++ Trace.lookup a parts ++
    Trace.trash a parts = _
  rw [hp,hl,ht,List.append_nil,List.append_assoc]
  rfl

theorem Exact.enabled (h : Exact a parts) : Trace.Families a parts :=
  ⟨h.permutation.mp,h.lookup.mp⟩

theorem Exact.trace (h : Exact a parts) :
    Vm.execution (choice a parts) = parts.allIdentities ∧
    validateExecutionManifest (choice a parts) parts.allIdentities = .ok () := by
  rw [← package_eq]
  exact ⟨(Trace.preserved h.enabled 0 []).2,Trace.validate h.enabled 0 []⟩

end Emit

end Qvm

#assert_axioms Qvm.Emit.labels_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.relative_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.data_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.no_callbacks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.package_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.plan_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.compile_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.markers_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.ranges [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.exact_of [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Exact.items [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Exact.enabled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Exact.trace [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
