import Midfall.Compiler.Coverage.Pcs.Norms

/-! Exact memory requirements and explicit capacity bounds, including rolled evaluation tables. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
variable {α β : Type} {xs : List α} {ys : List β}
  {a : α} {b : β} {i n : Nat} {qs : List Query}
  {pts : List Int} {rs : List Row} {t : Index}
  {s : IntermediateSets} {c : CommitmentEntry}

variable {m : ConstraintSystemMeta} {d : Data} {bs : List (List CommitmentEntry)}

def rolled (bs : List (List CommitmentEntry)) (ps : List (List Int)) :=
  ((bs.zip ps).filterMap fun (es,rs) =>
    if qEvalStrategy es == QEvalStrategy.rolled then some (es.length * rs.length) else none).foldl max 0

def requirements (m : ConstraintSystemMeta) (d : Data) (s : IntermediateSets)
    (bs : List (List CommitmentEntry)) : PcsMemoryRequirements :=
  {rotPointsWords := (btreeSetFromList intCmp (s.pointSets.flatMap id)).length
   x1PowersWords := (bs.map List.length).foldl max 0
   qComWords := 0
   qEvalSetWords := (s.pointSets.map List.length).foldl (fun x y => x+y) 0
   qEvalSourceTableWords := rolled bs s.pointSets
   qComTraceMsm := FinalMsmShape.fromTerms (qComTraceTerms m d bs)
   finalMsm := finalMsmShape m d bs}

structure Limited (p : PcsMemoryRequirements) : Prop where
  rot : p.rotPointsWords ≤ 4000000
  powers : p.x1PowersWords ≤ 2000
  com : p.qComWords = 0
  sets : p.qEvalSetWords ≤ 4000000
  source : p.qEvalSourceTableWords ≤ 4000000
  trace : p.qComTraceMsm.inputBytes ≤ 43520000
  final : p.finalMsm.inputBytes ≤ 87040000160
  traceBytes : p.qComTraceMsm.inputBytes = p.qComTraceMsm.terms * 160
  finalBytes : p.finalMsm.inputBytes = p.finalMsm.terms * 160

theorem rolled_limit (hd : Indexed 2000 s) (hb : Groups s bs) :
    rolled bs s.pointSets ≤ 4000000 := by
  apply maximum (by decide)
  intro a ha
  obtain ⟨⟨cs,r⟩,hcr,he⟩ := List.mem_filterMap.mp ha
  dsimp only at he
  split at he
  · cases he
    exact Nat.mul_le_mul (hb.limits hd (List.of_mem_zip hcr).1).2
      (hd.rows _ (List.of_mem_zip hcr).2).2
  · contradiction

theorem limited (hd : Indexed 2000 s) (hb : Groups s bs)
    (hl : linearizationTermCount m ≤ 136) :
    Limited (requirements m d s bs) := by
  refine ⟨?_,?_,rfl,?_,rolled_limit hd hb,trace_max hd hb hl,final_max hd hb hl,rfl,rfl⟩
  · exact (tree_max _ _).trans ((mass (xs := s.pointSets)
      (fun _ h => (hd.rows _ h).2)).trans (Nat.mul_le_mul_right _ hd.width))
  · refine maximum (by decide) ?_
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact (hb.limits hd hu).2
  · have hw := hd.width
    have h := sum (z := 0) (xs := s.pointSets.map List.length) (n := 2000) (by
      intro r hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      exact (hd.rows _ hu).2)
    rw [List.length_map] at h
    exact h.trans (by omega)

theorem memory (hi : intermediateSets m d = .ok s)
    (hc : commitmentsBySet s s.pointSets.length = .ok bs) (h : 0 < s.pointSets.length) :
    memoryRequirements m d = .ok (requirements m d s bs) := by
  rw [memoryRequirements,hi]
  simp only [bind,Except.bind,beq_iff_eq,Nat.ne_of_gt h,ite_false,hc]
  rfl

structure Planned (m : ConstraintSystemMeta) (d : Data) (s : IntermediateSets)
    (bs : List (List CommitmentEntry)) : Prop where
  generated : intermediateSets m d = .ok s
  indexed : Indexed 2000 s
  count : s.pointSets.length = m.numPointSets
  positive : 0 < s.pointSets.length
  grouped : commitmentsBySet s s.pointSets.length = .ok bs
  groups : Groups s bs
  small : linearizationTermCount m ≤ 136

theorem Planned.memory (h : Planned m d s bs) :
    memoryRequirements m d = .ok (requirements m d s bs) ∧ Limited (requirements m d s bs) :=
  ⟨Pcs.memory h.generated h.grouped h.positive,limited h.indexed h.groups h.small⟩

end Pcs


#assert_axioms Pcs.rolled_limit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.limited [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Planned.memory [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
