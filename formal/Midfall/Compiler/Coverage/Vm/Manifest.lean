import Midfall.Compiler.Coverage.Vm.Differences

/-! The generator's execution manifest preserves precisely the identities expanded by the checked VM, including expressions and callback tags. Prove validation succeeds for all legal selections without trusting a Boolean comparison of metadata. -/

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


abbrev Row := QuotientIdentity × QuotientExecutionKind
abbrev Entry := QuotientExecutionManifestEntry
abbrev Step := List Entry → QuotientProgramItem → Except String (List Entry)

def legal (q : QuotientProgramPlan) : QuotientProgramItem → Prop
  | .identity _ => True
  | .nativeIdentity n => n < q.nativeIdentities.length
  | .nativePermutation => q.nativePermutationIdentities ≠ []
  | .nativeLookup => q.nativeLookupIdentities ≠ []

def kind : QuotientProgramItem → QuotientExecutionKind
  | .identity _ => .interpreted
  | .nativeIdentity n => .nativeIdentity n
  | .nativePermutation => .nativePermutation
  | .nativeLookup => .nativeLookup

def tagged (k : QuotientExecutionKind) (ids : List QuotientIdentity) : List Row :=
  ids.map fun i => (i,k)

def block (q : QuotientProgramPlan) (p : QuotientProgramItem) : List Row :=
  tagged (kind p) (Vm.expandItem q p)

def rowsOf (q : QuotientProgramPlan) : List Row :=
  tagged .inline q.inlineIdentities ++ q.items.flatMap (block q) ++
    tagged .structuredTail q.structuredTailIdentities

def entry (x : Row) := quotientExecutionEntry x.1 x.2

variable {q : QuotientProgramPlan} {items : List QuotientProgramItem}
  {p : QuotientProgramItem} {i : QuotientIdentity} {ids : List QuotientIdentity}
  {n k j : Nat}


theorem projected (q : QuotientProgramPlan) : (rowsOf q).map Prod.fst = Vm.execution q := by
  simp [rowsOf,Vm.execution,List.map_flatMap,block,tagged,Function.comp_def]

theorem nth {A : Type} (xs : List A) (i : Nat) : listNth xs i = xs[i]? := by
  induction xs generalizing i with
  | nil => simp [listNth]
  | cons a xs ih => cases i <;> simp [listNth,ih]

private theorem loop (step : Step)
    (h : ∀ p ∈ items, legal q p)
    (hs : ∀ out p, legal q p → step out p = .ok (out ++ (block q p).map entry))
    (out : List Entry) :
    items.foldlM step out = .ok (out ++ (items.flatMap (block q)).map entry) := by
  induction items generalizing out with
  | nil => simp; rfl
  | cons a items ih =>
    rw [List.forall_mem_cons] at h
    rw [List.foldlM_cons,hs out a h.1,List.flatMap_cons,List.map_append,← List.append_assoc]
    exact ih h.2 _

private theorem expand (step : Step)
    (h : ∀ p ∈ q.items, legal q p)
    (hs : ∀ out p, legal q p → step out p = .ok (out ++ (block q p).map entry)) :
    (q.items.foldlM step
      (q.inlineIdentities.map fun i => quotientExecutionEntry i .inline) >>= fun out =>
        Except.ok (out ++ q.structuredTailIdentities.map fun i =>
          quotientExecutionEntry i .structuredTail)) = .ok ((rowsOf q).map entry) := by
  rw [loop step h hs,rowsOf,List.map_append,List.map_append,tagged,tagged,
    List.map_map,List.map_map]
  rfl

theorem manifest (h : ∀ p ∈ q.items, legal q p) :
    executionManifest q = .ok ((rowsOf q).map entry) := by
  unfold executionManifest
  apply expand _ h
  intro out p hp
  cases p with
  | identity i => rfl
  | nativePermutation =>
    have hn : q.nativePermutationIdentities ≠ [] := hp
    simp [block,Vm.expandItem,hn,tagged,entry,kind,Function.comp_def]
  | nativeLookup =>
    have hn : q.nativeLookupIdentities ≠ [] := hp
    simp [block,Vm.expandItem,hn,tagged,entry,kind,Function.comp_def]
  | nativeIdentity n =>
    have hn : n < q.nativeIdentities.length := hp
    simp [nth,List.getElem?_eq_getElem hn,block,Vm.expandItem,tagged,entry,kind]

private theorem check (xs : List Row) (k : Nat)
    (step : (Entry × QuotientIdentity) × Nat → Except String Unit)
    (hf : ∀ x j, step ((entry x,x.1),j) = .ok ()) :
    List.forM (((xs.map entry).zip (xs.map Prod.fst)).zipIdx k) step = .ok () := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.zipIdx_cons,
      List.forM_eq_forM,List.forM_cons,hf]
    exact ih _

private theorem same_source (s : QuotientIdentitySource) : (s != s) = false := by
  cases s <;> simp [bne,BEq.beq,instBEqQuotientIdentitySource.beq]

private theorem same_target (t : QuotientTarget) : (t != t) = false := by
  cases t <;> simp [bne,BEq.beq,instBEqQuotientTarget.beq]

theorem validated (h : ∀ p ∈ q.items, legal q p) (he : Vm.execution q = ids) :
    validateExecutionManifest q ids = .ok () := by
  rw [← he,← projected,validateExecutionManifest,manifest h]
  simp only [bind,Except.bind,List.length_map,bne_self_eq_false,Bool.false_eq_true,ite_false]
  refine check (rowsOf q) 0 _ ?_
  intro x j
  apply ite_eq_right
  simp only [entry,quotientExecutionEntry,bne_self_eq_false,same_source,same_target,
    Bool.or_self,Bool.false_eq_true,not_false_eq_true]

end Trace

end Qvm

#assert_axioms Qvm.Trace.projected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.nth [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.manifest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.validated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

