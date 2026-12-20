import Midfall.Compiler.Coverage.Pcs.Place
import Midfall.Compiler.Coverage.Pcs.Sort

/-! The stable sort induces a total inverse map on the occupied slots. -/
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

variable {ord : List Nat}

def source (ord : List Nat) (i : Nat) : Nat := ord[i]?.getD 0

theorem source_eq (h : i < ord.length) : source ord i = ord[i] := by
  simp [source,h]

theorem sources (ord : List Nat) : (List.range ord.length).map (source ord) = ord := by
  refine List.ext_getElem (by simp) ?_
  intro i hi hi'
  simp [source,hi']

theorem remapped (hp : ord.Perm (List.range n)) :
    ∃ m, (List.range ord.length).foldlM (remap ord) (List.replicate n 0) = .ok m ∧
      m.length = n ∧ ∀ j k : Nat, ord[j]? = some k → m[k]? = some j := by
  have hd : ((List.range ord.length).map (source ord)).Nodup := by
    rw [sources]
    exact hp.nodup_iff.mpr List.nodup_range
  let init := List.replicate n 0
  have hi : init.length = n := List.length_replicate ..
  have step (j : Nat) (hj : j ∈ List.range ord.length) :
      source ord j < init.length ∧ ∃ v, j = v ∧
        ∀ acc : List Nat, acc.length = init.length →
          remap ord acc j = .ok (acc.set (source ord j) v) := by
    have h := List.mem_range.mp hj
    rw [source_eq h]
    have hm := List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem h))
    refine ⟨hi.symm ▸ hm,j,rfl,?_⟩
    intro acc ha
    exact consume (listGetMut_eq_ok _ _ _ h) (put _ _ _ _ ((ha.trans hi).symm ▸ hm))
  obtain ⟨m,hm,hl,he,_⟩ := place (remap ord) (source ord) Eq _ init hd step
  refine ⟨m,hm,hl.trans hi,?_⟩
  intro j k hk
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨_,rfl,hs⟩ := he j (List.mem_range.mpr hj)
  rwa [source_eq hj] at hs

abbrev loadSet (s : IntermediateSets) (i : Nat) :=
  listGetMut s.pointSets i "proofs/solidity-verifier/src/lowering/kzg/mod.rs:528"

structure Reordered (s : IntermediateSets) (ord m : List Nat) (ps : List (List Int)) : Prop where
  size : ps.length = s.pointSets.length
  index : ∀ i, i < s.pointSets.length → ∃ j, m[i]? = some j ∧ ps[j]? = s.pointSets[i]?
  back : ∀ j, j < ps.length → ∃ i, i < s.pointSets.length ∧ m[i]? = some j

theorem reordered (hp : ord.Perm (List.range s.pointSets.length)) :
    ∃ m ps, (List.range ord.length).foldlM (remap ord)
      (List.replicate s.pointSets.length 0) = .ok m ∧
      ord.mapM (loadSet s) = .ok ps ∧ Reordered s ord m ps := by
  obtain ⟨m,hm,hl,he⟩ := remapped hp
  have hl' : ord.length = s.pointSets.length := hp.length_eq.trans List.length_range
  have ok (i : Nat) (hi : i ∈ ord) : ∃ r, loadSet s i = .ok r :=
    ⟨_,listGetMut_eq_ok _ _ _ (List.mem_range.mp (hp.mem_iff.mp hi))⟩
  obtain ⟨ps,hps,hsize⟩ := traverse ok
  have hpair := mapped_pairs hps
  refine ⟨m,ps,hm,hps,hsize.trans hl',?_,?_⟩
  · intro i hi
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (hp.mem_iff.mpr (List.mem_range.mpr hi))
    obtain ⟨a,ha,h⟩ := pair_at hpair hj
    have hx := Except.ok.inj ((listGetMut_eq_ok _ _ _ hi).symm.trans h)
    exact ⟨j,he j i hj,ha.trans (by rw [← hx,List.getElem?_eq_getElem hi])⟩
  · intro j hj
    have hj' : j < ord.length := hsize ▸ hj
    exact ⟨ord[j],List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hj')),
      he j _ (List.getElem?_eq_getElem hj')⟩

end Pcs


#assert_axioms Pcs.source_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.sources [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.remapped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.reordered [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
