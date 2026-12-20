import Midfall.Compiler.Coverage.Pcs.Packing

/-! Stable grouping is a filter at each set number, with a nonempty rectangular matrix of evaluation words. -/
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

abbrev appendSlot (acc : List (List CommitmentEntry)) (c : CommitmentEntry) :=
  pushAt acc c.setIndex c "proofs/solidity-verifier/src/lowering/kzg/mod.rs:746"

def atSet (cs : List CommitmentEntry) (i : Nat) := cs.filter fun c => c.setIndex == i

theorem groupPartition (cs : List CommitmentEntry) (init : List (List CommitmentEntry))
    (h : ∀ c ∈ cs, c.setIndex < init.length) :
    ∃ buckets, cs.foldlM appendSlot init = .ok buckets ∧ buckets.length = init.length ∧
      ∀ i, (hi : i < init.length) → buckets[i]? = some (init[i] ++ atSet cs i) := by
  induction cs generalizing init with
  | nil =>
    refine ⟨_,rfl,rfl,?_⟩
    intro i hi
    simp [atSet,hi]
  | cons c cs ih =>
    have hj := h c List.mem_cons_self
    let acc := init.set c.setIndex (init[c.setIndex] ++ [c])
    have hl : acc.length = init.length := List.length_set ..
    have hs : appendSlot init c = .ok acc := by
      unfold appendSlot pushAt
      exact consume (listGetMut_eq_ok _ _ _ hj) (put _ _ _ _ hj)
    obtain ⟨out,ho,ho',hk⟩ := ih acc (by
      rw [hl]; exact fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    refine ⟨out,?_,ho'.trans hl,?_⟩
    · rw [List.foldlM_cons]
      exact consume hs ho
    · intro i hi
      rw [hk i (hl.symm ▸ hi)]
      by_cases he : c.setIndex = i
      · subst i
        simp [acc,atSet]
      · have he' : i ≠ c.setIndex := Ne.symm he
        simp [acc,atSet,he,he']

structure Groups (s : IntermediateSets) (bs : List (List CommitmentEntry)) : Prop where
  size : bs.length = s.pointSets.length
  set : ∀ i, i < s.pointSets.length → bs[i]? = some (atSet s.commitments i)

variable {bs : List (List CommitmentEntry)}

theorem buckets (h : Bounded s) :
    ∃ bs, commitmentsBySet s s.pointSets.length = .ok bs ∧ Groups s bs := by
  let init := List.replicate s.pointSets.length ([] : List CommitmentEntry)
  have hl : init.length = s.pointSets.length := List.length_replicate ..
  obtain ⟨bs,he,hb,hc⟩ := groupPartition s.commitments init (by rw [hl]; exact h)
  refine ⟨bs,he,hb.trans hl,?_⟩
  intro i hi
  rw [hc _ (hl.symm ▸ hi)]
  simp [init]

theorem Groups.limits (g : Groups s bs) (h : Indexed n s) {cs : List CommitmentEntry}
    (hc : cs ∈ bs) : 0 < cs.length ∧ cs.length ≤ n := by
  obtain ⟨i,hi,hx⟩ := List.mem_iff_getElem.mp hc
  have hi' : i < s.pointSets.length := g.size ▸ hi
  have he := Option.some.inj ((g.set _ hi').symm.trans (List.getElem?_eq_getElem hi))
  rw [← hx,← he]
  obtain ⟨c,hc,hk⟩ := h.filled i hi'
  exact ⟨List.length_pos_of_mem (List.mem_filter.mpr ⟨hc,beq_iff_eq.mpr hk⟩),
    (List.length_filter_le ..).trans h.size⟩

theorem Groups.width (g : Groups s bs) (h : Indexed n s)
    {j : Nat} {cs : List CommitmentEntry} {rs : List Int}
    (hc : bs[j]? = some cs) (hr : s.pointSets[j]? = some rs) (he : c ∈ cs) :
    c.setIndex = j ∧ c.evals.length = rs.length ∧ c ∈ s.commitments := by
  have hj := (List.getElem?_eq_some_iff.mp hr).choose
  cases Option.some.inj (hc.symm.trans (g.set j hj))
  obtain ⟨hm,hk⟩ := List.mem_filter.mp he
  have he' : c.setIndex = j := eq_of_beq hk
  obtain ⟨_,ht,hl⟩ := h.aligned c hm
  rw [he',hr] at ht
  cases ht
  exact ⟨he',hl,hm⟩

end Pcs


#assert_axioms Pcs.groupPartition [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.buckets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Groups.limits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Groups.width [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
