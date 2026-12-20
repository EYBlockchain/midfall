import Midfall.Compiler.Coverage.Vm.Package
import Midfall.Compiler.Coverage.Vm.DiagnosticProfile

/-! Bound the four identity ranges, selectors, callback indices and selector exponents ahead of encoding. In particular the enabled structured permutation and lookup markers each stand for nonempty ranges. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Trace

variable {q : QuotientProgramPlan} {items : List QuotientProgramItem}
  {p : QuotientProgramItem} {i : QuotientIdentity} {ids : List QuotientIdentity}
  {n k j : Nat}

variable {parts : QuotientIdentityParts} {a : ConstraintSystemMeta} {sel : List Nat}
  {f : FieldCtx FrR} {cs : ConstraintSystem FrR} {d : Data}


variable {v : Key} {nPub b : Nat} {chunks' : Array Nat} {s : Streams}

structure Counts (a : ConstraintSystemMeta) (parts : QuotientIdentityParts) : Prop where
  gates : parts.gates.length = a.protocol.quotient.gates
  permutation : parts.permutation.length = a.protocol.quotient.permutation
  lookup : parts.lookup.length = a.protocol.quotient.lookup
  trash : parts.trash.length = a.protocol.quotient.trash
  columns : parts.sortedSimple = sortedNats a.simpleSelectorCols

theorem counts (hp : Descriptor.parts f cs a d = .ok parts) : Counts a parts := by
  unfold Descriptor.parts at hp
  obtain ⟨⟨_,_⟩,_,hp⟩ := Runs.bind.mp hp
  obtain ⟨_,_,hp⟩ := Runs.bind.mp hp
  split at hp
  case isFalse => contradiction
  obtain ⟨_,_,hp⟩ := Runs.bind.mp hp
  obtain ⟨_,_,hp⟩ := Runs.bind.mp hp
  obtain ⟨_,_,hp⟩ := Runs.bind.mp hp
  obtain ⟨_,_,hp⟩ := Runs.bind.mp hp
  dsimp only at hp
  split at hp
  case isFalse => contradiction
  rename_i hg
  split at hp
  case isFalse => contradiction
  rename_i hp'
  split at hp
  case isFalse => contradiction
  rename_i hl
  split at hp
  case isFalse => contradiction
  rename_i ht
  cases hp
  exact ⟨eq_of_beq hg,eq_of_beq hp',eq_of_beq hl,eq_of_beq ht,rfl⟩

theorem Counts.length (h : Counts a parts) :
    parts.allIdentities.length = a.protocol.quotient.total := by
  simp only [QuotientIdentityParts.allIdentities,List.length_append,h.gates,h.permutation,
    h.lookup,h.trash,QuotientIdentityPlan.total]

theorem lookup_count (s : Streams) : s.identities.lookup = s.chunks.sum + s.chunks.length*2 := by
  simp only [Streams.identities,← List.sum_eq_foldl]
  induction s.chunks with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.sum_cons,List.length_cons]
    omega

theorem lookup_pos (s : Streams) :
    0 < s.identities.lookup ↔ 0 < s.chunks.length := by
  rw [lookup_count]
  cases s.chunks <;> simp

theorem permutation_pos (s : Streams) :
    0 < s.identities.permutation ↔ 0 < s.sets := by
  simp only [Streams.identities]
  split <;> simp_all
  omega

theorem families (h : Counts (s.metadata.setNumPointSets k) parts) :
    Families (s.metadata.setNumPointSets k) parts := by
  constructor
  · intro hpos
    have hlen : parts.permutation.length = s.identities.permutation := h.permutation
    exact List.ne_nil_of_length_pos (hlen.symm ▸ (permutation_pos s).mpr hpos)
  · intro hpos
    have hlen : parts.lookup.length = s.identities.lookup := h.lookup
    exact List.ne_nil_of_length_pos (hlen.symm ▸ (lookup_pos s).mpr hpos)

structure Limits (a : ConstraintSystemMeta) : Prop where
  main : 0 < a.protocol.quotient.gates ∧ a.protocol.quotient.gates ≤ 128
  count : a.protocol.quotient.total ≤ 833
  columns : a.simpleSelectorCols.length ≤ 128
  unique : a.simpleSelectorCols.Nodup

theorem bounded (h : Initial v nPub b chunks') (k : Nat) :
    Limits ((schedule v b chunks').metadata.setNumPointSets k) := by
  let u := schedule v b chunks'
  have hs : u.sets ≤ 64 := h.key.sets
  have hp : u.identities.permutation ≤ 129 := by
    simp only [Streams.identities]; split <;> omega
  have ht : u.identities.trash ≤ 16 := h.dimensions.trash
  have hw : u.chunks.sum ≤ u.chunks.length * 33 := by
    change chunks'.toList.sum ≤ chunks'.toList.length * 33
    simpa using List.sum_le_length_nsmul chunks'.toList 33 h.bound
  have hb : u.chunks.length ≤ 16 := by
    change chunks'.toList.length ≤ 16
    rw [Array.length_toList,h.length]
    exact h.dimensions.lookups
  have hl : u.identities.lookup ≤ 560 := by rw [lookup_count]; omega
  have hg : 0 < u.identities.gates ∧ u.identities.gates ≤ 128 := by
    change 0 < (schedule v b chunks').gates ∧ (schedule v b chunks').gates ≤ 128
    rw [gateCount]
    exact h.dimensions.equations
  refine ⟨hg,?_,column_bound h,distinct v⟩
  change u.identities.total ≤ 833
  rw [QuotientIdentityPlan.total]
  omega

structure Sizes (parts : QuotientIdentityParts) : Prop where
  main : 0 < parts.gates.length ∧ parts.gates.length ≤ 128
  count : parts.allIdentities.length ≤ 833
  columns : parts.sortedSimple.length ≤ 128
  unique : parts.sortedSimple.Nodup
  dense : Selector.Dense parts.allIdentities parts.sortedSimple.length

theorem sizes (h : Limits a) (hp : Descriptor.parts f cs a d = .ok parts) :
    Sizes parts := by
  have hc := counts hp
  refine ⟨hc.gates.symm ▸ h.main,hc.length.trans_le h.count,?_,?_,
    Selector.ordered (Manifest.from_typed hp).2⟩
  · rw [hc.columns,sortedNats,List.length_mergeSort]
    exact h.columns
  · rw [hc.columns,sortedNats,List.nodup_mergeSort]
    exact h.unique

theorem Sizes.power (h : Sizes parts) : (foldPlan parts).maxPower ≤ 833 :=
  h.dense.upper.trans h.count

theorem Sizes.callbacks_bound (h : Sizes parts) (a : ConstraintSystemMeta)
    (k : Nat) (sel : List Nat) : (package a parts k sel).nativeIdentities.length ≤ 128 := by
  apply (Trace.count (parts.gates.drop k) sel).trans
  rw [List.length_drop]
  exact (Nat.sub_le ..).trans h.main.2

theorem Sizes.target (h : Sizes parts) (a : ConstraintSystemMeta)
    (k : Nat) (sel : List Nat) (hi : i ∈ parts.allIdentities) :
    Vm.targetOk (package a parts k sel) i (Selector.name parts.sortedSimple (Selector.slot i)) =
      true :=
  Selector.Dense.target_ok (Q := package a parts k sel) h.dense hi rfl
    (h.columns.trans (by decide)) (h.count.trans (by decide))

end Trace

end Qvm

#assert_axioms Qvm.Trace.counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Counts.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.lookup_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.lookup_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.permutation_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.families [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Sizes.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Sizes.callbacks_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.Sizes.target [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
