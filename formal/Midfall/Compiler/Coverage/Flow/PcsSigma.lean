import Midfall.Compiler.Coverage.Flow.PcsZOrder

/-! Zipped query vectors and the ordered permutation-common commitments. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


variable {α β γ θ ρ : Type} {xs : List α} {ys : List β} {zs : List γ}
variable (δ : Fr r)

theorem zipped {f : Nat × (α × β) → θ} {g : γ → θ}
    (hx : xs.length = n) (hy : ys.length = n) (hz : zs.length = n)
    (he : ∀ i x y z, xs[i]? = some x → ys[i]? = some y → zs[i]? = some z →
      f (i,x,y) = g z) :
    ((List.range n).zip (xs.zip ys)).map f = zs.map g := by
  apply List.ext_getElem (by simp [hx,hy,hz])
  intro i hi hj
  rw [List.getElem_map,List.getElem_zip,List.getElem_range,List.getElem_zip,List.getElem_map]
  exact he i _ _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)

theorem by_index {f : Nat × (α × β) → θ} {g : Nat → θ}
    (hx : xs.length = n) (hy : ys.length = n)
    (he : ∀ i x y, xs[i]? = some x → ys[i]? = some y → f (i,x,y) = g i) :
    ((List.range n).zip (xs.zip ys)).map f = (List.range n).map g := by
  apply zipped hx hy List.length_range
  intro i x y z h₁ h₂ h₃
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h₃
  rw [List.getElem_range]
  exact he i x y h₁ h₂

theorem find_index [BEq α] [LawfulBEq α] {xs : List (α × β)} {k : α} {w : β}
    (h : (xs.map Prod.fst).Nodup) (hk : (xs.map Prod.fst)[i]? = some k)
    (hw : (xs.map Prod.snd)[i]? = some w) : hashMapGet xs k = some w := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨y,hy,hi'⟩ := Pcs.sigma_point (List.getElem_mem hi)
    (show (xs.map Prod.fst).length = (xs.map Prod.snd).length by simp)
  have he : (xs.map Prod.fst).zip (xs.map Prod.snd) = xs := by
    clear h hk hw hi hy hi'
    induction xs <;> simp_all
  rw [he,h.idxOf_getElem,hw] at hi'
  rw [he] at hy
  cases hi'
  exact hy

theorem Frame.sigma_columns (h : Frame v n a cs k cfg l) :
    l.data.permutationComms.map Prod.fst = (schedule v a cs).columns ∧
    l.data.permutationEvals.map Prod.fst = (schedule v a cs).columns := by
  rw [h.allocated]
  exact ⟨List.map_fst_zip (by simp [Allocation.points,takeIter]),Allocation.domain ..⟩

theorem Frame.sigma (h : Frame v n a cs k cfg l) :
    let s := schedule v a cs
    (collector v s l δ).common.toList =
      (s.columns.map PcsQuerySource.permutationCommon).map (emit v s l) := by
  intro s
  have h₁ : (collector v s l δ).vk.permutation.commitments.toList =
      (l.data.permutationComms.map Prod.snd).map base := (h.sigma_eq (δ := δ)).symm
  have h₂ : (collector v s l δ).sigma.permutationEvals.toList =
      (l.data.permutationEvals.map Prod.snd).map (value l) := h.sigma_terms δ
  obtain ⟨hp,he⟩ := h.sigma_columns
  have hm : ((l.data.permutationComms.map Prod.snd).map base).length = s.columns.length := by
    rw [List.length_map,List.length_map]
    simpa only [List.length_map] using congrArg List.length hp
  have hn : ((l.data.permutationEvals.map Prod.snd).map (value l)).length = s.columns.length := by
    rw [List.length_map,List.length_map]
    simpa only [List.length_map] using congrArg List.length he
  unfold Opening.Collector.common Permutation.CommonEvaluated.queries
  dsimp only
  rw [h₁,h₂,List.length_zip,hm,hn,min_self]
  conv => rhs; rw [List.map_map]
  apply zipped hm hn rfl
  intro i x y c hx hy hc
  obtain ⟨p,hp',rfl⟩ := Pcs.index_map hx
  obtain ⟨w,he',rfl⟩ := Pcs.index_map hy
  have hm := find_index (xs := l.data.permutationComms) (k := c)
    (hp.symm ▸ h.form.permutation) (by rw [hp]; exact hc) hp'
  have hn := find_index (xs := l.data.permutationEvals) (k := c)
    (he.symm ▸ h.form.permutation) (by rw [he]; exact hc) he'
  have hs : queryFromPlan (.permutationCommon c) s.metadata l.data =
      .ok (Generator.Query.new p 0 w) := by rw [queryFromPlan,hm,hn]; rfl
  have hidx : s.columns.idxOf c = i := by
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hc
    exact h.form.permutation.idxOf_getElem i hi
  rw [Function.comp_apply,query_eq hs]
  simp only [native,Generator.Query.new,point_zero,ref,hidx]
  rfl

#assert_axioms Frame.sigma [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
