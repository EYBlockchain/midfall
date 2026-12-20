import Midfall.Compiler.Coverage.Record.Expand
import Midfall.Compiler.Coverage.Vm.Link

/-! Build the fold context and recover every selector location from the actual descriptor traversal and compiled gates. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Record

open Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator
open Direct (Build Families Gates)
open Midfall.Generator.QuotientFoldCompute

variable {b k j m : Nat} {cs : Array Nat} {δ : FrR}
  {l : Direct.Layout} {w : Vm.Plan} {gs : Gates} {families : Families}
  {a : ConstraintSystemMeta} {parts : QuotientIdentityParts}
  {ys : List QuotientIdentityManifestEntry} {e : QuotientIdentityManifestEntry}
  {ctx : FoldContext} {recd : FoldRecord} {f : Row} {fs : List Row}
  {cols : List Nat} {bucket : FoldBucket} {label : FoldLabel}
  {α β γ : Type} {z : α} {zs : List α}
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192


variable {f₀ : FieldCtx FrR} {system : ConstraintSystem FrR} {d : Data}
  {idn : QuotientIdentity} {ids : List QuotientIdentity}
  {chunks : List Nat} {strm : Streams}

variable {labels : List FoldLabel} {bs : List (Option Nat)}


def manifestContext (l : Direct.Layout) (ys : List QuotientIdentityManifestEntry) : FoldContext :=
  let n := l.frame.meta_.protocol.quotient
  { manifest := ⟨ys,n.gates,n.permutation,n.lookup,n.trash,l.columns⟩
    m := l.count, permutationSets := l.frame.meta_.numPermutationZs
    lookupChunks := l.frame.meta_.protocol.lookupChunks
    yPow := l.power 0
    buckets := (List.range l.columns.length).map fun i => l.selector + i * 32
    selectorAccMptr := l.selector, simpleSelectorCols := l.columns }

structure LayoutData (l : Direct.Layout) (parts : QuotientIdentityParts) : Prop where
  columns : l.columns = parts.sortedSimple
  distinct : l.columns.Nodup
  size : l.count = l.frame.meta_.protocol.quotient.total
  products : l.frame.meta_.protocol.quotient.permutation = permCount l.frame.meta_.numPermutationZs

open Qvm.Selector (names)

theorem ready (hl : LayoutData l parts)
    (hp : Descriptor.parts f₀ system l.frame.meta_ l.frame.data = .ok parts) :
    ∃ ctx, Direct.foldContext l parts = .ok ctx ∧ ctx.simpleSelectorCols = l.columns ∧
      ctx.m = l.count ∧ Ordered ctx (visits system l.frame.meta_) (names l.columns parts.allIdentities) := by
  obtain ⟨_,_,es,he,hg⟩ := Manifest.from_typed hp
  rw [← hl.columns] at he
  let c := manifestContext l es
  have hd : es.map (·.globalIndex) = List.range l.count := by
    rw [hl.size,List.range_eq_range']; exact hg
  have hs : es.length = l.count := by
    simpa only [List.length_map,List.length_range] using congrArg List.length hd
  obtain ⟨hn,hb⟩ := entries (chunks:=l.frame.meta_.protocol.lookupChunks) hl.distinct he
  have htag : tags c = gateKeys system.gates.toList ++ extraKeys l.frame.meta_ :=
    hn.trans (sources hp).full
  refine ⟨c,?_,rfl,rfl,?_,hs,hd,?_,?_,hb⟩
  · rw [Direct.foldContext,he]
    rfl
  · rfl
  · rw [htag]
    exact distinct _ _
  · rw [htag]
    exact join (gate_labels _) (extra_labels rfl rfl hl.products)

theorem selectors (hp : Descriptor.parts f₀ system a d = .ok parts)
    (hd : Direct.compileGates system system.gates.toList = some gs) :
    names parts.sortedSimple parts.gates = gs.map Prod.fst := by
  exact (Qvm.Trace.source hp).names.trans (Qvm.Trace.labels hd).symm

theorem suffix (hp : Descriptor.parts f₀ system a d = .ok parts) :
    names parts.sortedSimple parts.allIdentities =
      names parts.sortedSimple parts.gates ++ List.replicate
        (parts.permutation.length + parts.lookup.length + parts.trash.length) none := by
  have hm := Qvm.Trace.source hp
  have h : ∀ xs ys, names parts.sortedSimple (xs ++ ys) =
      names parts.sortedSimple xs ++ names parts.sortedSimple ys := fun _ _ => List.map_append
  rw [QuotientIdentityParts.allIdentities,h,h,h,hm.permutation,hm.lookup,hm.trash,
    List.replicate_add,List.replicate_add]
  simp only [List.append_assoc]

end Record

#assert_axioms Record.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.suffix [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
