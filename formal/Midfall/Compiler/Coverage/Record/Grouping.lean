import Midfall.Compiler.Coverage.Vm.Schedule

/-! The fold checker’s ordered grouping and partial lookup recover each row exactly once under a duplicate-free projection. -/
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
  {ctx : FoldContext} {recd : FoldRecord}
  {cols : List Nat} {bucket : FoldBucket} {label : FoldLabel}
  {α β γ : Type} {z : α} {zs : List α}
set_option maxHeartbeats 1250000
set_option maxRecDepth 8192



abbrev Row := Midfall.Generator.QuotientFold.Fold

variable {f : Row} {fs : List Row} {key : Row → Nat}

theorem filtered (hd : (fs.map key).Nodup) (hf : f ∈ fs) :
    fs.filter (fun x => key x == key f) = [f] := by
  induction fs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at hd
    rcases List.mem_cons.mp hf with rfl | hf
    · have hnil : xs.filter (fun y => key y == key f) = [] :=
        List.filter_eq_nil_iff.mpr (fun y hy h => hd.1 (List.mem_map.mpr ⟨y,hy,eq_of_beq h⟩))
      rw [List.filter_cons,hnil]; simp
    · have hne : key x ≠ key f := fun h => hd.1 (List.mem_map.mpr ⟨f,hf,h.symm⟩)
      simp [hne,ih hd.2 hf]

theorem single (hd : (fs.map key).Nodup) {r : Nat} {xs : List Row}
    (hs : (r,xs) ∈ orderedGroupByKey fs key) : xs.length = 1 := by
  unfold orderedGroupByKey at hs
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hs
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp
    (List.mem_mergeSort.mp (List.mem_eraseDups.mp hi))
  cases he
  rw [filtered hd hx,List.length_singleton]

theorem assoc {g : Nat → α} {ks : List Nat} (hi : i ∈ ks) :
    (ks.map (fun k => (k,g k))).lookup i = some (g i) := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    by_cases h : i = k
    · subst k
      simp
    · rw [List.map_cons,List.lookup,beq_eq_false_iff_ne.mpr h]
      exact ih ((List.mem_cons.mp hi).resolve_left h)

theorem group (hd : (fs.map key).Nodup) (hf : f ∈ fs) :
    (orderedGroupByKey fs key).lookup (key f) = some [f] := by
  have he : key f ∈ (sortedNats (fs.map key)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_mergeSort.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩))
  rw [orderedGroupByKey,assoc he,filtered hd hf]

theorem used (hf : f ∈ fs) :
    key f ∈ (orderedGroupByKey fs key).map Prod.fst := by
  have he : key f ∈ (sortedNats (fs.map key)).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_mergeSort.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩))
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem he,rfl⟩

end Record

#assert_axioms Record.filtered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.assoc [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.group [propext, Classical.choice, Quot.sound] native []
#assert_axioms Record.used [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
