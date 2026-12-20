import Midfall.Compiler.Coverage.Record.Indices

/-! Run the upstream manifest checker, including both grouping passes and the final search for an unused weight. -/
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



/-- The constant number of calls of one straight-line site. -/
theorem each {body : α → PUnit → Except String (ForInStep PUnit)}
    (ok : ∀ x ∈ zs, body x ⟨⟩ = .ok (.yield ⟨⟩)) :
    forIn zs PUnit.unit body = .ok ⟨⟩ := by
  induction zs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons,ok x (List.mem_cons_self ..)]
    exact ih fun a ha => ok a (List.mem_cons_of_mem _ ha)

def BucketOrder (ctx : FoldContext) : Prop :=
  ctx.buckets = (List.range ctx.simpleSelectorCols.length).map
    (fun j => ctx.selectorAccMptr + j * 32)

theorem bucket_addr (hc : BucketOrder ctx) (hm : (n,i) ∈ ctx.buckets.zipIdx) :
    n = ctx.selectorAccMptr + i * Generator.wordBytes := by
  have he : ctx.buckets[i]? = some n := List.mem_zipIdx_iff_getElem?.mp hm
  obtain ⟨hu,hv⟩ := List.getElem?_eq_some_iff.mp he
  rw [hc,List.length_map,List.length_range] at hu
  rw [hc,List.getElem?_map,List.getElem?_range hu] at he
  exact (Option.some.inj he).symm

theorem checked {chunks : List (List Row)}
    (hc : BucketOrder ctx)
    (hx : (recd.sites.map (expandSite recd ctx)).mapM id = .ok chunks)
    (h : Aligned ctx chunks.flatten) :
    Midfall.Generator.QuotientFold.check recd ctx = .ok () := by
  rw [Midfall.Generator.QuotientFold.check]
  refine Runs.bind.mpr ⟨(),?_,?_⟩
  · simp [guardErr,h.size]
  refine Runs.bind.mpr ⟨PUnit.unit,each ?_,?_⟩
  · rintro ⟨e,i⟩ hi
    have hu := (h.indexed i e (List.mem_zipIdx_iff_getElem?.mp hi)).1
    simp only [hu,bne_self_eq_false,guardErr,Bool.false_eq_true,ite_false]
    rfl
  refine Runs.bind.mpr ⟨(),?_,?_⟩
  · unfold BucketOrder at hc
    simp [guardErr,hc]
  refine Runs.bind.mpr ⟨PUnit.unit,each ?_,?_⟩
  · rintro ⟨addr,j⟩ hj
    simp only [bucket_addr hc hj,bne_self_eq_false,guardErr,Bool.false_eq_true,ite_false]
    rfl
  refine Runs.bind.mpr ⟨chunks,hx,?_⟩
  refine Runs.bind.mpr ⟨PUnit.unit,each ?_,?_⟩
  · rintro ⟨j,ls⟩ hj
    simp only [single h.positions hj]
    rfl
  refine Runs.bind.mpr ⟨PUnit.unit,each ?_,?_⟩
  · rintro ⟨k,ls⟩ hk
    simp only [single h.weights hk]
    rfl
  refine Runs.bind.mpr ⟨PUnit.unit,each ?_,?_⟩
  · rintro ⟨e,i⟩ hi
    obtain ⟨f,he,hk,hb⟩ := h.get (i:=i) (e:=e) (List.mem_zipIdx_iff_getElem?.mp hi)
    dsimp only
    rw [he]
    simp only [hk,bne_self_eq_false]
    refine Runs.bind.mpr ⟨(),rfl,Runs.bind.mpr ⟨(),?_,rfl⟩⟩
    cases ht : e.target <;> cases ht' : f.bucket <;>
      simp only [matchesTarget,ht,ht'] at hb ⊢ <;> first | rfl | contradiction | rw [hb]; rfl
  simp only [h.all_used]

end Record

#assert_axioms Record.each [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.bucket_addr [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
