import Midfall.Compiler.Coverage.Vm.Valid

/-! Selector indices in the bytecode name columns in the native verifier. Prove that relabelling the sparse schedule along the compiler's injective column table preserves every cumulative gap and tail. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Selector

open Midfall.CheckedGenerator.Vm.Execution (lookup_mem)
open Midfall.CheckedGenerator.Fold (Bucket validGaps gapFor)

variable {ids : List QuotientIdentity} {idn : QuotientIdentity} {c d i n k j : Nat}


variable {cols : List Nat} {Q : QuotientProgramPlan}

def name (cols : List Nat) (b : Bucket) : Bucket := b.bind fun k => cols[k]?

def names (cols : List Nat) (ids : List QuotientIdentity) : List Bucket :=
  ids.map (name cols ∘ slot)

theorem name_iff (hn : cols.Nodup) (hc : cols[c]? = some k) (b : Bucket) :
    name cols b = some k ↔ b = some c := by
  cases b with
  | none => simp [name]
  | some i =>
    change cols[i]? = some k ↔ some i = some c
    have hb := (List.getElem?_eq_some_iff.mp hc).choose
    rw [← hc,eq_comm,hn.getElem?_inj hb,Option.some.injEq,eq_comm]

theorem valid_names (hn : cols.Nodup) (hc : cols[c]? = some k) (ids : List QuotientIdentity)
    (t : Nat) (gs : List (Option Nat)) (prev : Option Nat) :
    validGaps k t (names cols ids) gs prev = validGaps c t (ids.map slot) gs prev := by
  induction ids generalizing gs prev with
  | nil => cases gs <;> rfl
  | cons a xs ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      rw [names,List.map_cons,List.map_cons,validGaps,validGaps,Function.comp_apply]
      by_cases h : slot a = some c
      · rw [ite_eq_left h,ite_eq_left ((name_iff hn hc _).mpr h),← ih]
        rfl
      · rw [ite_eq_right h,ite_eq_right (mt (name_iff hn hc _).mp h),← ih]
        rfl

theorem zip_mem {t : Nat} (hc : (k,t) ∈ cols.zip (plan ids cols.length).tailExponents) :
    ∃ c, cols[c]? = some k ∧ t = trailing ids.length (positions ids c) := by
  obtain ⟨c,he⟩ := List.mem_iff_getElem?.mp hc
  rw [List.getElem?_eq_some_iff] at he
  obtain ⟨hb,he⟩ := he
  have h := hb
  rw [List.length_zip] at h
  obtain ⟨hk,ht⟩ := lt_min_iff.mp h
  rw [List.getElem_zip] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hx := tail_at ids _ c hk
  rw [List.getElem?_eq_getElem ht] at hx
  exact ⟨c,List.getElem?_eq_getElem hk,Option.some.inj hx⟩

theorem Dense.valid_names (h : Dense ids cols.length) (hn : cols.Nodup)
    (ct : Nat × Nat) (hm : ct ∈ cols.zip (plan ids cols.length).tailExponents) :
    validGaps ct.1 ct.2 (names cols ids) (plan ids cols.length).gapsByIdentity none = true := by
  obtain ⟨k,t⟩ := ct
  obtain ⟨c,hc,rfl⟩ := zip_mem hm
  rw [Selector.valid_names hn hc]
  exact h.valid_gaps ((List.getElem?_eq_some_iff.mp hc).choose)

theorem Dense.named (h : Dense ids cols.length) (hi : idn ∈ ids) :
    (name cols (slot idn)).isSome = (slot idn).isSome := by
  cases he : slot idn with
  | none => rfl
  | some c =>
    change cols[c]?.isSome = true
    simp [h.valid _ hi _ he]

theorem Dense.pattern (h : Dense ids cols.length) :
    (plan ids cols.length).gapsByIdentity.map Option.isSome =
      (names cols ids).map Option.isSome := by
  rw [h.shape,names,List.map_map,List.map_map]
  exact List.map_congr_left (fun _ hi => (h.named hi).symm)

theorem Dense.mark (h : Dense ids Q.sortedSimple.length) (hi : idn ∈ ids) :
    Vm.mark Q idn = (idx idn,some (name Q.sortedSimple (slot idn))) := by
  cases he : idn.target with
  | main => simp [Vm.mark,idx,name,slot,he]
  | selector c =>
    have hc := h.valid _ hi c (by simp [slot,he])
    simp [Vm.mark,idx,name,slot,he,hc]

theorem Dense.marked (h : Dense ids Q.sortedSimple.length) :
    ids.map (Vm.mark Q) = Vm.expected (names Q.sortedSimple ids) := by
  suffices aux : ∀ xs : List QuotientIdentity, xs ⊆ ids →
      ∀ k, xs.map idx = List.range' k xs.length →
        xs.map (Vm.mark Q) = ((names Q.sortedSimple xs).zipIdx k).map
          (fun (b,j) => (j,some b)) from
    aux ids (List.Subset.refl _) 0 (h.range.trans List.range_eq_range')
  intro xs hs k hk
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_subset] at hs
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at hk
    rw [List.map_cons,h.mark hs.1,hk.1,ih hs.2 (k+1) hk.2]
    rw [names,names,List.map_cons,List.zipIdx_cons,List.map_cons]
    rfl

theorem written (sp : SelectorFoldPlan) :
    ((selectorTailUpdates sp).map fun t => (t.selectorOffset,t.powerOffset)) =
      Vm.tailWrites sp.tailExponents := by
  rw [selectorTailUpdates,List.map_filterMap,List.filterMap_map,Vm.tailWrites]
  apply congrArg (fun f => sp.tailExponents.zipIdx.filterMap f)
  funext u
  rcases u with ⟨t,c⟩
  by_cases h : t = 0
  · simp [h]
  · simp [h,Generator.wordBytes]

end Selector

end Qvm

#assert_axioms Qvm.Selector.name_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.valid_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.zip_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.valid_names [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.named [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.pattern [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.mark [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.marked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.written [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

