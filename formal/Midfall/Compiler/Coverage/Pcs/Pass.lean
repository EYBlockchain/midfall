import Midfall.Compiler.Coverage.Pcs.Update

/-! Exact grouping result, verifier order invariance and point-set count. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw
variable {qs : List Query} {q : Query} {c : EcPoint}

theorem step (h : site q ∉ qs.map site) :
    constructIntermediateSetsImpl.step1Pass (rows qs,firsts (rot qs)) q =
      .ok (rows (qs ++ [q]),firsts (rot (qs ++ [q]))) := by
  simp only [constructIntermediateSetsImpl.step1Pass,seek]
  have hl := located qs q
  cases hp : (firsts (rot qs)).findIdx? fun p => p == q.rotation
  all_goals
    simp only [hp,Prod.mk.injEq] at hl
    dsimp only
    rw [hl.1,hl.2]
    by_cases hc : q.comm ∈ keys qs
    · rw [pos_find hc,rows_old hc]
      have hind : pos (keys qs) q.comm < (rows qs).length := by
        rw [rows,List.length_map]; exact pos_lt hc
      have hn : ((row qs q.comm).2.1.findIdx? (fun z => z == pos (rot qs) q.rotation)) = none :=
        List.findIdx?_eq_none_iff.mpr fun i hi =>
          Bool.eq_false_iff.mpr fun he => fresh_index h (eq_of_beq he ▸ hi)
      refine consume (read (current hc) "proofs/solidity-verifier/src/lowering/kzg/mod.rs:436") ?_
      simp only [row] at hn ⊢
      rw [hn]
      exact consume (put (rows qs) _ (extended qs q) _ hind) rfl
    · rw [(pos_absent hc).1,rows_new hc]
      rfl

theorem first_pass (h : Unique qs) : collect qs = .ok (rows qs,firsts (rot qs)) := by
  induction qs using List.reverseRecOn with
  | nil => rfl
  | append_singleton qs q ih =>
    rw [Unique,List.map_append,List.map_singleton,List.nodup_append] at h
    have hm : site q ∉ qs.map site := fun h' => h.2.2 _ h' _ List.mem_cons_self rfl
    rw [collect,List.foldlM_append]
    refine consume (ih h.1) ?_
    rw [List.foldlM_cons,step hm]
    rfl

def width (qs : List Query) := (build (rows qs)).length

theorem intermediate (h : Unique qs) :
    ∃ s, constructIntermediateSetsImpl qs = .ok s ∧ Bounded s ∧
      s.pointSets.length = width qs ∧ width qs ≤ qs.length := by
  obtain ⟨v,hv,hb,he,hl⟩ := (fits h).assembled
  rw [impl]
  refine ⟨v,consume (first_pass h) hv,hb,he,he.symm.le.trans (hl.trans ?_)⟩
  rw [rows,List.length_map]
  exact (first_le _).trans (by simp [keys])

theorem equiv (h : Unique qs) {us : List Query} (hu : Unique us)
    (hc : firsts (keys qs) = firsts (keys us))
    (hr : firsts (rot qs) = firsts (rot us))
    (he : ∀ c, onKey qs c = onKey us c) :
    constructIntermediateSetsImpl qs = constructIntermediateSetsImpl us := by
  have hs : rows qs = rows us := by
    rw [rows,rows,hc]
    apply List.map_congr_left
    intro c _
    simp only [row,he,pos,hr]
  rw [impl,impl,first_pass h,first_pass hu,hr,hs]

theorem count {m : ConstraintSystemMeta} {d : Data}
    (hx : queries m d = .ok qs) (hd : d.dummyEvalWords = []) (h : Unique qs) :
    numPointSets m d = .ok (width qs) := by
  obtain ⟨s,hs,hb,he,_⟩ := intermediate h
  obtain ⟨out,ho,hol⟩ := sorted hb
  have hm : intermediateSets m d = .ok out := by
    rw [intermediateSets,hx]
    simp only [hd,List.isEmpty_nil,ite_true,pure_bind]
    exact consume (v := qs) rfl (consume hs ho)
  rw [numPointSets,hm,← he,← hol]
  rfl

end Pcs


#assert_axioms Pcs.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.first_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.intermediate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.equiv [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.count [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
