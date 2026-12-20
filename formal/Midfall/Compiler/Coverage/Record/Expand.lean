import Midfall.Compiler.Coverage.Record.Jobs

/-! Run the real straight-line expansion, connect each expanded site to its declared entry, then check the full resulting fold. -/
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


namespace Ordered
variable (h : Ordered ctx labels bs)
include h

theorem lengths : labels.length = ctx.m ∧ bs.length = ctx.m := by
  have hh := h.labelsOK.length_eq
  rw [tags,List.length_map,h.size] at hh
  exact ⟨hh,h.addresses.length_eq.trans h.size⟩

theorem resolves {pair : Job} (hx : (pair,i) ∈ (labels.zip bs).zipIdx) :
    resolve pair.1 ctx = .ok i ∧ i < ctx.m := by
  obtain ⟨hi,hp⟩ := List.getElem?_eq_some_iff.mp
    (List.mem_zipIdx_iff_getElem?.mp hx)
  change i < (labels.zip bs).length at hi
  change (labels.zip bs)[i] = pair at hp
  rw [List.getElem_zip] at hp
  rw [List.length_zip] at hi
  have hl := (lt_min_iff.mp hi).1
  have ht := hl.trans_eq h.labelsOK.length_eq
  subst pair
  exact ⟨h.labelsOK.get hl ht i h.unique (List.getElem?_eq_getElem ht),
    hl.trans_eq h.lengths.1⟩

theorem aligned :
    Aligned ctx (((labels.zip bs).zipIdx).map (row ctx)) := by
  refine ⟨h.size,by rw [List.length_map,List.length_zipIdx,List.length_zip,
      h.lengths.1,h.lengths.2,min_self],?_⟩
  intro i e he
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  have hb : i < bs.length := hi.trans_eq h.addresses.length_eq.symm
  have hl := hi.trans_eq (h.size.trans h.lengths.1.symm)
  have hc : e.globalIndex = i := by
    have hh := congrArg (fun xs => xs[i]?) h.dense
    rw [List.getElem?_map,he,List.getElem?_range (hi.trans_eq h.size)] at hh
    exact Option.some.inj hh
  have hx : i < ((labels.zip bs).zipIdx.map (row ctx)).length := by
    rw [List.length_map,List.length_zipIdx,List.length_zip]
    exact lt_min hl hb
  refine ⟨hc,_,List.getElem?_eq_getElem hx,?_⟩
  rw [List.getElem_map,List.getElem_zipIdx,List.getElem_zip,Nat.zero_add]
  have hv := h.addresses.get hb hi
  simp only [List.get_eq_getElem] at hv
  rw [List.getElem?_eq_getElem hi] at he
  cases he
  exact ⟨rfl,rfl,hv⟩

theorem checks :
    Midfall.Generator.QuotientFold.check
      (straight (scheduled ctx.simpleSelectorCols ctx.m 0 labels bs)) ctx = .ok () := by
  refine checked (chunks := (labels.zip bs).zipIdx.map fun p => [row ctx p]) h.buckets ?_ ?_
  · unfold straight scheduled
    simp only [List.map_map,Function.comp_def]
    apply sequence_ok
    rintro ⟨p,i⟩ hp
    obtain ⟨hr,hi⟩ := h.resolves hp
    exact single_step rfl hr hi
  · rw [singles]
    exact h.aligned
end Ordered

end Record

#assert_axioms Record.Ordered.lengths [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.Ordered.resolves [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.Ordered.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.Ordered.checks [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
