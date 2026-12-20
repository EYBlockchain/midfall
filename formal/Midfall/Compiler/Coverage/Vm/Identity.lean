import Midfall.Compiler.Coverage.Vm.Sizes

/-! Recover the exact targets and arithmetic expressions from the four identity-building loops, including the stateful gate visitor, column-position lookup, diagnostic metadata and the structured family descriptors. -/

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


open Midfall.CheckedGenerator.Fold (Bucket)

theorem position {cols : List Nat} {c : Nat} (h : positionOf cols c = some n) :
    cols[n]? = some c := by
  suffices aux : ∀ (xs : List Nat) (k : Nat), positionOf.go xs c k = some n →
      ∃ j, n = k + j ∧ xs[j]? = some c by
    obtain ⟨j,hj,he⟩ := aux cols 0 h
    rw [hj,Nat.zero_add]
    exact he
  intro xs
  induction xs with
  | nil => intros; contradiction
  | cons a xs ih =>
    intro k he
    rw [positionOf.go] at he
    split at he
    · rename_i h
      cases he
      exact ⟨0,rfl,congrArg some (eq_of_beq h)⟩
    · obtain ⟨j,hj,ht⟩ := ih _ he
      exact ⟨j+1,by omega,ht⟩

theorem project {A B C : Type} {xs : List A} {ys : List B} {f : A → Except Fault B}
    (out : B → C) (src : A → C) (h : xs.mapM f = .ok ys)
    (hf : ∀ a b, f a = .ok b → out b = src a) : ys.map out = xs.map src := by
  induction xs generalizing ys with
  | nil => cases h; rfl
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,hb,h⟩ := Runs.bind.mp h
    obtain ⟨zs,hz,h⟩ := Runs.bind.mp h
    cases h
    rw [List.map_cons,ih hz,hf _ _ hb,List.map_cons]

theorem projected_main {A : Type} {xs : List A} {f : A → Except Fault QuotientIdentity}
    (cols : List Nat) (h : xs.mapM f = .ok ids)
    (hf : ∀ a b, f a = .ok b → b.target = .main) :
    Selector.names cols ids = List.replicate ids.length none := by
  rw [Selector.names,project _ (fun _ => none) h (by
    intro a b he
    simp [Selector.name,Selector.slot,hf _ _ he])]
  simp [Runs.length_mapM h]

structure Source (f : FieldCtx FrR) (s : ConstraintSystem FrR)
    (a : ConstraintSystemMeta) (d : Data) (parts : QuotientIdentityParts) : Prop where
  names : Selector.names parts.sortedSimple parts.gates =
    s.gates.toList.flatMap Diagnostics.labels
  gates : (polys s.gates.toList).mapM (quotientExprFromPlonkExpr f.repr a d) =
    .ok (parts.gates.map QuotientIdentity.expr)
  permutation : Selector.names parts.sortedSimple parts.permutation =
    List.replicate parts.permutation.length none
  lookup : Selector.names parts.sortedSimple parts.lookup =
    List.replicate parts.lookup.length none
  trash : Selector.names parts.sortedSimple parts.trash =
    List.replicate parts.trash.length none

theorem source (hp : Descriptor.parts f cs a d = .ok parts) :
    Source f cs a d parts := by
  unfold Descriptor.parts at hp
  obtain ⟨⟨items,u⟩,hi,hp⟩ := Runs.bind.mp hp
  obtain ⟨exprs,he,hp⟩ := Runs.bind.mp hp
  split at hp
  case isFalse => contradiction
  rename_i hlen
  obtain ⟨gs,hg,hp⟩ := Runs.bind.mp hp
  obtain ⟨ps,hp',hp⟩ := Runs.bind.mp hp
  obtain ⟨ls,hl,hp⟩ := Runs.bind.mp hp
  obtain ⟨ts,ht,hp⟩ := Runs.bind.mp hp
  dsimp only at hp
  split at hp
  case isFalse => contradiction
  split at hp
  case isFalse => contradiction
  split at hp
  case isFalse => contradiction
  split at hp
  case isFalse => contradiction
  cases hp
  have hsize := eq_of_beq hlen
  let cols := sortedNats a.simpleSelectorCols
  let out : QuotientIdentity → Bucket × QuotientExpr :=
    fun z => (Selector.name cols (Selector.slot z),z.expr)
  have hgate := project out (fun x => (x.1.1.simpleSelectorIndex,x.1.2)) hg (by
    rintro ⟨⟨it,expr⟩,j⟩ q e
    dsimp only at e
    cases ht : it.simpleSelectorIndex with
    | none =>
      simp only [ht] at e
      cases e
      simp [out,Selector.name,Selector.slot]
    | some x =>
      simp only [ht] at e
      cases hx : positionOf (sortedNats a.simpleSelectorCols) x with
      | none => simp only [hx] at e; contradiction
      | some ix =>
        simp only [hx] at e
        cases e
        have hx' : cols[ix]? = some x := position hx
        simp [out,Selector.name,Selector.slot,hx'])
  constructor
  · have hn := congrArg (List.map Prod.fst) hgate
    have hz := List.map_fst_zip (Nat.le_of_eq hsize)
    have hh := congrArg (List.map (fun i : GateComputation FrR × QuotientExpr => i.1.simpleSelectorIndex))
      (List.zipIdx_map_fst 0 (items.zip exprs))
    have hx := congrArg (List.map (fun i : GateComputation FrR => i.simpleSelectorIndex)) hz
    simp only [List.map_map,Function.comp_def] at hn hh hx
    exact hn.trans (hh.trans (hx.trans (Diagnostics.gate_visit hi).2))
  · have hn := congrArg (List.map Prod.snd) hgate
    have hh := congrArg (List.map Prod.snd) (List.zipIdx_map_fst 0 (items.zip exprs))
    rw [List.map_snd_zip hsize.symm.le] at hh
    simp only [List.map_map,Function.comp_def] at hn hh
    change _ = Except.ok (ε := Fault) (gs.map QuotientIdentity.expr)
    rw [show gs.map QuotientIdentity.expr = exprs from hn.trans hh]
    exact he
  · apply projected_main cols hp'
    rintro ⟨_,_⟩ q e
    cases e; rfl
  · apply projected_main cols hl
    rintro ⟨_,_⟩ q e
    cases e; rfl
  · apply projected_main cols ht
    rintro ⟨_,_⟩ q e
    cases e; rfl

end Trace

end Qvm

#assert_axioms Qvm.Trace.position [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.project [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.projected_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.source [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
