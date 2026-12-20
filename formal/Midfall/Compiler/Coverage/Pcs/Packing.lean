import Midfall.Compiler.Coverage.Pcs.Permutation
import Midfall.Compiler.Coverage.Pcs.Indexed

/-! Stable remapping preserves occupied, bounded, rectangular point sets. -/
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

def replace (c : CommitmentEntry) (j : Nat) : CommitmentEntry :=
  {c with setIndex := j}

theorem update_ok {m : List Nat} {j : Nat} (hi : m[c.setIndex]? = some j) :
    update m c = .ok (replace c j) := consume (read hi _) rfl

theorem Indexed.sorted (h : Indexed n s) :
    ∃ out, sortSets s = .ok out ∧ Indexed n out ∧ out.pointSets.length = s.pointSets.length := by
  let ord := insertionSortBy (lenIndexLt (s.pointSets.map List.length))
    (List.range s.pointSets.length)
  have hp : ord.Perm (List.range s.pointSets.length) := sort_perm _ _
  obtain ⟨m,ps,hm,hp',hr⟩ := reordered (s := s) hp
  have ok (u : CommitmentEntry) (hu : u ∈ s.commitments) :
      ∃ c, update m u = .ok c := by
    obtain ⟨j,hj,_⟩ := hr.index _ (h.bounded u hu)
    exact ⟨_,update_ok hj⟩
  obtain ⟨cs,he,hlen⟩ := traverse ok
  have hpairs := mapped_pairs he
  refine ⟨⟨cs,ps⟩,?_,⟨hlen.le.trans h.size,hr.size.le.trans h.width,?_,?_,?_⟩,hr.size⟩
  · unfold sortSets
    exact consume hm (consume hp' (consume he rfl))
  · intro r hv
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
    obtain ⟨i,hi,hm⟩ := hr.back j (List.getElem?_eq_some_iff.mp hj).choose
    obtain ⟨k,hk,hps⟩ := hr.index i hi
    cases Option.some.inj (hk.symm.trans hm)
    exact h.rows _ (List.mem_of_getElem? (hps.symm.trans hj))
  · intro u hu
    obtain ⟨c,hc,hcu⟩ := pair_mem_right hpairs hu
    obtain ⟨r,hi,ha⟩ := h.aligned c hc
    obtain ⟨j,hj,hps⟩ := hr.index _ (h.bounded c hc)
    cases Except.ok.inj (hcu.symm.trans (update_ok hj))
    exact ⟨r,hps.trans hi,ha⟩
  · intro j hj
    obtain ⟨i,hi,hm⟩ := hr.back j hj
    obtain ⟨c,hc,rfl⟩ := h.filled i hi
    obtain ⟨u,hu,hcu⟩ := pair_mem_left hpairs hc
    cases Except.ok.inj (hcu.symm.trans (update_ok hm))
    exact ⟨_,hu,rfl⟩

theorem positioned {m : ConstraintSystemMeta} {d : Data} (h : Unique qs)
    (hq : queries m d = .ok qs) (hd : d.dummyEvalWords = []) :
    ∃ s, intermediateSets m d = .ok s ∧ Indexed qs.length s := by
  obtain ⟨s,he,hb⟩ := indexed h
  obtain ⟨out,ho,h',_⟩ := hb.sorted
  refine ⟨out,?_,h'⟩
  simp only [intermediateSets,hq,hd,List.isEmpty_nil,↓reduceIte]
  exact consume (v := qs) rfl (consume (v := qs) rfl (consume he ho))

end Pcs


#assert_axioms Pcs.update_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Indexed.sorted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.positioned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
