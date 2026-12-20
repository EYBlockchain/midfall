import Midfall.Compiler.Middle.Projections

/-! Translate row-wise storage to contiguous point and scalar arrays,
using the true array widths. The helper walk advances independently
of the accumulator walk. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

open Midfall.CheckedGenerator.Parser (Row Slot Event Dimensions Saved advice products lookups trash helperGroup)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {p q n : Nat}


open Midfall.CheckedGenerator.Parser (saved_append saved_cons)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)

theorem point_mem {qs : List G} {i : Nat} {Q : G} (p : Nat) (hi : qs[i]? = some Q) :
    Row.point (p+128*i) Q ∈ pointRows p qs := by
  induction qs generalizing i p with
  | nil => simp at hi
  | cons a qs ih =>
    rw [pointRows]
    cases i with
    | zero => cases hi; exact List.mem_cons_self
    | succ i =>
      rw [show p+128*(i+1) = p+128+128*i by omega]
      exact List.mem_cons_of_mem _ (ih (p+128) hi)

theorem field_mem {zs : List FrR} {i : Nat} {z : FrR} (f : Nat → FrR → Row G) (p : Nat)
    (hi : zs[i]? = some z) : f (p+32*i) z ∈ fieldRows f p zs := by
  induction zs generalizing i p with
  | nil => simp at hi
  | cons a zs ih =>
    rw [fieldRows]
    cases i with
    | zero => cases hi; exact List.mem_cons_self
    | succ i =>
      rw [show p+32*(i+1) = p+32+32*i by omega]
      exact List.mem_cons_of_mem _ (ih (p+32) hi)

theorem saved_points {qs : List G} (h : Saved codec cd s.memory (pointRows p qs)) :
    g1Stored codec s p qs := fun _ _ hi => h _ (point_mem _ hi)

theorem saved_scalars {zs : List FrR} (h : Saved codec cd s.memory (fieldRows .eval p zs)) :
    Weights.stored s p zs := fun _ _ hi => h _ (field_mem _ _ hi)

theorem saved_qevals {zs : List FrR} (h : Saved codec cd s.memory (fieldRows .qeval p zs))
    (hc : s.env.calldata = cd.data.toList) :
    ∀ i z, zs[i]? = some z → wordFrom s.env.calldata (p+32*i) = frWord z := by
  intro i z hi
  rw [hc,wordFrom_cdWord]
  exact h _ (field_mem _ _ hi)

theorem saved_advice (ha : l.meta_.adviceIndices = List.range n) {tr : Weights.Trace G}
    (h : Saved codec cd s.memory (pointRows (pn l.memory.adviceCommsMptrBase) (advice tr))) :
    g1Advice codec s l tr := by
  intro i j Q hj hQ
  rw [ha] at hj
  have hi := (List.getElem?_eq_some_iff.mp hj).choose
  rw [List.length_range] at hi
  cases Option.some.inj ((List.getElem?_range hi).symm.trans hj)
  exact saved_points h _ _ (by rw [advice,Array.getElem?_toList]; exact hQ)

theorem points_append {xs ys : List G} (ha : g1Stored codec s p xs)
    (hb : g1Stored codec s (p+128*xs.length) ys) :
    g1Stored codec s p (xs ++ ys) := by
  intro i Q hi
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h] at hi
    exact ha i Q hi
  · rw [List.getElem?_append_right (by omega)] at hi
    rw [show p+128*i = p+128*xs.length+128*(i-xs.length) by omega]
    exact hb _ _ hi

theorem points_cons {Q : G} {qs : List G} (ha : bytesAt s p 128 = codec.toEip Q)
    (hb : g1Stored codec s (p+128) qs) : g1Stored codec s p (Q::qs) := by
  intro i v hi
  cases i with
  | zero => cases hi; exact ha
  | succ i =>
    rw [show p+128*(i+1) = p+128+128*i by omega]
    exact hb _ _ hi

theorem saved_groups {vs : List (Logup.Committed G)}
    (h : Saved codec cd s.memory (groupRows p q vs)) :
    g1Stored codec s p (vs.flatMap (·.helperPolys.toList)) ∧
    g1Stored codec s q (vs.map (·.accumulator)) := by
  induction vs generalizing p q with
  | nil => constructor <;> intro i Q h <;> simp at h
  | cons v vs ih =>
    rw [groupRows,saved_append,saved_cons] at h
    obtain ⟨hs,hq,ht⟩ := h
    obtain ⟨ha,hb⟩ := ih ht
    rw [List.flatMap_cons,List.map_cons]
    exact ⟨points_append (saved_points hs) (by rw [Array.length_toList]; exact ha), points_cons hq hb⟩

#assert_axioms saved_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms saved_scalars [propext, Classical.choice, Quot.sound] native []
#assert_axioms saved_qevals [propext, Classical.choice, Quot.sound] native []
#assert_axioms saved_advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms saved_groups [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

