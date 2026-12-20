import Midfall.Compiler.Coverage.Vm.Selection
import Midfall.Compiler.Coverage.Vm.Schedule

/-! Preservation of identity order and callback bodies for the actual hybrid planner, independently of the native-gate heuristic and prefix size. The same construction admits an arithmetic-only gate stream with the structured protocol families intact. -/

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


def regular (ids : List QuotientIdentity) := ids.map QuotientProgramItem.identity

def permutation (a : ConstraintSystemMeta) (parts : QuotientIdentityParts) :=
  if a.numPermutationZs > 0 then [QuotientProgramItem.nativePermutation]
  else regular parts.permutation

def lookup (a : ConstraintSystemMeta) (parts : QuotientIdentityParts) :=
  if a.numLookups > 0 then [QuotientProgramItem.nativeLookup]
  else regular parts.lookup

def trash (a : ConstraintSystemMeta) (parts : QuotientIdentityParts) : List QuotientProgramItem :=
  if a.numTrashcans > 0 then [] else regular parts.trash

def foldPlan (parts : QuotientIdentityParts) :=
  Selector.plan parts.allIdentities parts.sortedSimple.length

def package (a : ConstraintSystemMeta) (parts : QuotientIdentityParts) (k : Nat)
    (sel : List Nat) : QuotientProgramPlan :=
  let rest := parts.gates.drop k
  { inlineIdentities := parts.gates.take k
    items := gates rest sel ++ permutation a parts ++ lookup a parts ++ trash a parts
    nativeIdentities := callbacks rest sel
    nativePermutationIdentities := if a.numPermutationZs > 0 then parts.permutation else []
    nativeLookupIdentities := if a.numLookups > 0 then parts.lookup else []
    structuredTailIdentities := if a.numTrashcans > 0 then parts.trash else []
    sortedSimple := parts.sortedSimple
    hasNativePermutation := a.numPermutationZs > 0
    hasNativeLookup := a.numLookups > 0
    selectorFold := foldPlan parts }

structure Families (a : ConstraintSystemMeta) (parts : QuotientIdentityParts) : Prop where
  perm : a.numPermutationZs > 0 → parts.permutation ≠ []
  lookup : a.numLookups > 0 → parts.lookup ≠ []

theorem regular_ok (q : QuotientProgramPlan) (ids : List QuotientIdentity) :
    (∀ p ∈ regular ids, legal q p) ∧ (regular ids).flatMap (Vm.expandItem q) = ids := by
  constructor
  · intro p hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
    exact trivial
  · induction ids with
    | nil => rfl
    | cons i xs ih =>
      change (QuotientProgramItem.identity i :: regular xs).flatMap _ = _
      rw [List.flatMap_cons,ih]
      rfl

theorem perm_ok (hf : Families a parts) (k : Nat) (sel : List Nat) :
    (∀ p ∈ permutation a parts, legal (package a parts k sel) p) ∧
    (permutation a parts).flatMap (Vm.expandItem (package a parts k sel)) = parts.permutation := by
  rw [permutation]
  split
  · rename_i h
    simp [legal,package,Vm.expandItem,h,hf.perm h]
  · exact regular_ok .. 

theorem lookup_ok (hf : Families a parts) (k : Nat) (sel : List Nat) :
    (∀ p ∈ lookup a parts, legal (package a parts k sel) p) ∧
    (lookup a parts).flatMap (Vm.expandItem (package a parts k sel)) = parts.lookup := by
  rw [lookup]
  split
  · rename_i h
    simp [legal,package,Vm.expandItem,h,hf.lookup h]
  · exact regular_ok ..

theorem trash_ok (a : ConstraintSystemMeta) (parts : QuotientIdentityParts)
    (k : Nat) (sel : List Nat) :
    (∀ p ∈ trash a parts, legal (package a parts k sel) p) ∧
    (trash a parts).flatMap (Vm.expandItem (package a parts k sel)) ++
      (package a parts k sel).structuredTailIdentities = parts.trash := by
  rw [trash]
  split
  · rename_i h
    simp [package,h]
  · rename_i h
    obtain ⟨hv,he⟩ := regular_ok (package a parts k sel) parts.trash
    exact ⟨hv,by rw [he]; simp [package,h]⟩

theorem preserved (hf : Families a parts) (k : Nat) (sel : List Nat) :
    (∀ p ∈ (package a parts k sel).items, legal (package a parts k sel) p) ∧
    Vm.execution (package a parts k sel) = parts.allIdentities := by
  let q := package a parts k sel
  have hq : q.nativeIdentities = callbacks (parts.gates.drop k) sel := rfl
  obtain ⟨vg,eg⟩ := expanded hq
  obtain ⟨vp,ep⟩ := perm_ok hf k sel
  obtain ⟨vl,el⟩ := lookup_ok hf k sel
  obtain ⟨vt,et⟩ := trash_ok a parts k sel
  have hi : q.items = gates (parts.gates.drop k) sel ++ permutation a parts ++
      lookup a parts ++ trash a parts := rfl
  constructor
  · change ∀ p ∈ q.items, legal q p
    rw [hi,List.forall_mem_append,List.forall_mem_append,List.forall_mem_append]
    exact ⟨⟨⟨vg,vp⟩,vl⟩,vt⟩
  · change Vm.execution q = _
    rw [Vm.execution,hi,List.flatMap_append,List.flatMap_append,List.flatMap_append,eg]
    dsimp only [q]
    rw [ep,el,← List.append_assoc,← List.append_assoc,← List.append_assoc]
    rw [List.append_assoc _ _ (package _ _ _ _).structuredTailIdentities,et]
    change parts.gates.take k ++ parts.gates.drop k ++ _ ++ _ ++ _ = _
    rw [List.take_append_drop]
    rfl

theorem validate (hf : Families a parts) (k : Nat) (sel : List Nat) :
    validateExecutionManifest (package a parts k sel) parts.allIdentities = .ok () :=
  validated (preserved hf k sel).1 (preserved hf k sel).2

def cut (parts : QuotientIdentityParts) :=
  min parts.gates.length defaultHybridQuotientInlineIdentities

theorem ordinary (hp : quotientIdentityParts f cs a d = .ok parts) (hf : Families a parts)
    (hn : nativeGateIndices (parts.gates.drop (cut parts)) = .ok sel) :
    quotientProgramPlan f cs a d = .ok (package a parts (cut parts) sel) := by
  have hs := (Selector.actual hp).1
  unfold cut at hn
  simp only [quotientProgramPlan,hp,bind,Except.bind,hs,liftQVM,hn]
  change (match validateExecutionManifest (package a parts (cut parts) sel) parts.allIdentities with
          | .error _ => panicF (siteQ 524 "quotient execution plan must preserve the identity stream")
          | .ok () => pure (package a parts (cut parts) sel)) = _
  rw [validate hf]
  rfl

end Trace

end Qvm

#assert_axioms Qvm.Trace.regular_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.perm_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.lookup_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.trash_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.preserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.ordinary [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

