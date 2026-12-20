import Midfall.Compiler.Coverage.Record.Grouping

/-! From a pointwise check to distinct identity indices, distinct powers, complete coverage and exact selector destinations. -/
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
open Direct (Layout Build Families Gates)

variable {b k j m : Nat} {cs : Array Nat} {δ : FrR}
  {l : Direct.Layout} {w : Vm.Plan} {gs : Gates} {families : Families}
  {a : ConstraintSystemMeta} {parts : QuotientIdentityParts}
  {ys : List QuotientIdentityManifestEntry} {e : QuotientIdentityManifestEntry}
  {ctx : FoldContext} {recd : FoldRecord} {f : Row} {fs : List Row}
  {cols : List Nat} {bucket : FoldBucket} {label : FoldLabel}
  {α β γ : Type} {z : α} {zs : List α}
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192



/-- The order in which the literal emitter visits the manifest. -/
def matchesTarget (cols : List Nat) (entry : QuotientIdentityManifestEntry)
    (b : FoldBucket) : Bool :=
  match entry.target with
  | .main => match b with | .main => true | .selector _ => false
  | .selector s c =>
    match b with
    | .selector j => j == s && (List.head? (cols.drop j) == some c)
    | .main => false

structure Aligned (ctx : FoldContext) (items : List Row) : Prop where
  size : ctx.manifest.entries.length = ctx.m
  rows : items.length = ctx.m
  indexed : ∀ (i : Nat) (e : QuotientIdentityManifestEntry),
    ctx.manifest.entries[i]? = some e →
    e.globalIndex = i ∧ ∃ f : Row, items[i]? = some f ∧ f.j = i ∧ f.k = ctx.m - 1 - i ∧
      matchesTarget ctx.simpleSelectorCols e f.bucket = true

namespace Aligned
variable (h : Aligned ctx fs)
include h

theorem at_row (hi : i < fs.length) :
    fs[i].j = i ∧ fs[i].k = ctx.m - 1 - i := by
  have he : i < ctx.manifest.entries.length := hi.trans_eq (h.rows.trans h.size.symm)
  obtain ⟨_,f,hf,hj,hk,_⟩ := h.indexed _ _ (List.getElem?_eq_getElem he)
  rw [List.getElem?_eq_getElem hi] at hf
  cases hf
  exact ⟨hj,hk⟩

theorem positions : (fs.map (·.j)).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro u v he
  simp only [List.getElem_map,h.at_row _ |>.1] at he
  exact Fin.ext he

theorem weights : (fs.map (·.k)).Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro u v he
  simp only [List.getElem_map,h.at_row _ |>.2] at he
  have hu : u.val < ctx.m := u.isLt.trans_eq ((List.length_map ..).trans h.rows)
  have hv : v.val < ctx.m := v.isLt.trans_eq ((List.length_map ..).trans h.rows)
  apply Fin.ext
  omega

theorem all_used :
    (List.range ctx.m).find? (fun i =>
      !((orderedGroupByKey fs (·.k)).map Prod.fst).contains i) = none := by
  apply List.find?_eq_none.mpr
  intro k hk
  have hn := List.mem_range.mp hk
  have ht : ctx.m - 1 - k < fs.length := by rw [h.rows]; omega
  have hu := used (key := fun f => f.k) (List.getElem_mem ht)
  rw [(h.at_row ht).2,show ctx.m - 1 - (ctx.m - 1 - k) = k by omega] at hu
  simp [hu]

theorem get (he : ctx.manifest.entries[i]? = some e) :
    ∃ f, ((orderedGroupByKey fs (·.j)).lookup i).bind (·.head?) = some f ∧
      f.k = ctx.m - 1 - i ∧ matchesTarget ctx.simpleSelectorCols e f.bucket = true := by
  obtain ⟨_,f,hf,hj,hk,hb⟩ := h.indexed i e he
  have hu := group h.positions (List.mem_iff_getElem?.mpr ⟨i,hf⟩)
  rw [hj] at hu
  exact ⟨f,by rw [hu]; rfl,hk,hb⟩

end Aligned

end Record

#assert_axioms Record.Aligned.at_row [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.Aligned.positions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.Aligned.weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.Aligned.all_used [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.Aligned.get [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
