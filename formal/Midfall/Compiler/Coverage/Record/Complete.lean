import Midfall.Compiler.Coverage.Record.Sites

/-! The Direct fold record passes the complete checked permutation and weight validator. -/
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

theorem finish (hl : LayoutData l parts)
    (hp : Descriptor.parts f₀ system l.frame.meta_ l.frame.data = .ok parts)
    (hd : Direct.compileGates system system.gates.toList = some gs)
    (hf : families.sites = Callback.sites (Callback.labels l.frame.meta_)) :
    ∃ recd, Direct.record l gs parts families = .ok recd := by
  obtain ⟨ctx,hc,hcols,hm,ho⟩ := ready hl hp
  have hsrc := sources hp
  have ht := selectors hp hd
  have hlen : parts.gates.length = gs.length := by
    simpa only [Qvm.Selector.names,List.length_map] using congrArg List.length ht
  have hnames := suffix hp
  rw [ht,←hl.columns] at hnames
  have htags := hsrc.gates
  have hk : (gateKeys system.gates.toList).length = gs.length := by
    rw [←htags,List.length_map,hlen]
  have htg := at_gates (l:=l) (gs:=gs) (j:=0) (gate_tags hsrc)
  rw [htags] at htg
  have hx := ho.checks
  have hsz := ho.lengths
  rw [hnames,visits,hm] at hsz
  simp only [List.length_append,List.length_map,List.length_replicate,hk] at hsz
  have hrest : parts.permutation.length + parts.lookup.length + parts.trash.length =
      (Callback.labels l.frame.meta_).length := by omega
  rw [hcols,hm,visits,hnames,hrest,split_sites (by rw [List.length_map,hk,List.length_map]),
    ←callbacks (by rw [List.length_map,hk];omega),←hf] at hx
  unfold gateSites at htg
  unfold straight at hx
  unfold Direct.record
  rw [if_pos hlen.symm]
  simp only [bind,Except.bind,pure,Except.pure,htg,hc,hx]
  exact ⟨_,rfl⟩

end Record

#assert_axioms Record.finish [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
