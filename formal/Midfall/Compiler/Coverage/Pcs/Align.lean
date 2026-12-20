import Midfall.Compiler.Coverage.Pcs.Lists
import Midfall.Compiler.Coverage.BTree

/-! Every evaluation has a sorted position, and every position is filled. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

abbrev Row := EcPoint × List Nat × List Generator.Word

def align (ix : List Nat) (acc : List (Option Generator.Word)) : Nat × Generator.Word → Except Fault (List (Option Generator.Word))
  | (pi, ev) => do
    let pos ← match ix.findIdx? fun p => p == pi with
      | some p => pure p
      | none => throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:482")
    listSetMut acc pos (some ev) "proofs/solidity-verifier/src/lowering/kzg/mod.rs:483"

def unwrap : Option Generator.Word → Except Fault Generator.Word
  | some e => pure e
  | none => throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:488")

theorem placed {ix : List Nat} (hd : ix.Nodup) (ps : List (Nat × Generator.Word))
    (acc : List (Option Generator.Word)) (hl : acc.length = ix.length)
    (hm : ∀ i ∈ ps.map Prod.fst, i ∈ ix) :
    ∃ out, ps.foldlM (align ix) acc = .ok out ∧ out.length = ix.length ∧
      ∀ j, (hj : j < ix.length) → ((acc[j]'(hl.symm ▸ hj)).isSome ∨ ix[j] ∈ ps.map Prod.fst) →
        (out[j]?).join.isSome := by
  induction ps generalizing acc with
  | nil =>
    refine ⟨acc,rfl,hl,?_⟩
    intro j hj h
    rw [List.getElem?_eq_getElem (hl.symm ▸ hj)]
    simpa using h
  | cons p ps ih =>
    rcases p with ⟨i,e⟩
    simp only [List.map_cons,List.forall_mem_cons] at hm
    obtain ⟨k,hk,hfind⟩ := find hm.1
    have hix : ix[k] = i := eq_of_beq
      (List.findIdx?_eq_some_iff_getElem.mp hfind).choose_spec.1
    have step : align ix acc (i,e) = .ok (acc.set k (some e)) := by
      simp only [align,hfind]
      exact put _ _ _ _ (hl.symm ▸ hk)
    obtain ⟨ys,hy,hs,hy'⟩ := ih _ ((List.length_set ..).trans hl) hm.2
    refine ⟨ys,?_,hs,?_⟩
    · rw [List.foldlM_cons,step]; exact hy
    intro j hj h
    apply hy' j hj
    simp only [List.map_cons,List.mem_cons] at h
    rw [List.getElem_set]
    split
    · exact Or.inl rfl
    next hne =>
      rcases h with h|h|h
      · exact Or.inl h
      · exact (hne ((List.Nodup.getElem_inj_iff hd).mp (hix.trans h.symm))).elim
      · exact Or.inr h

theorem aligned (is : List Nat) (vs : List Generator.Word) (hl : is.length = vs.length) (hd : is.Nodup) :
    let ix := btreeSetFromList natCmp is
    ∃ out ev, (is.zip vs).foldlM (align ix) (List.replicate ix.length none) = .ok out ∧
      out.mapM unwrap = .ok ev ∧ ev.length = ix.length := by
  intro ix
  have hx : ix.Nodup := (Midfall.LoweringV3.btreeSetFromList_pairwise_lt_of_nodup _ hd).imp
    (fun h => Nat.ne_of_lt h)
  have he : (is.zip vs).map Prod.fst = is := List.map_fst_zip hl.le
  obtain ⟨out,ho,hs,hall⟩ := placed hx (is.zip vs) (List.replicate ix.length none)
    (List.length_replicate ..) (by rw [he]; exact fun i hi => (tree_mem _ _).mpr hi)
  have ok : ∀ o ∈ out, ∃ w, unwrap o = .ok w := by
    intro o hom
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hom
    have hij : j < ix.length := hs ▸ hj
    have h := hall j hij (.inr (by rw [he]; exact (tree_mem _ _).mp (List.getElem_mem hij)))
    rw [List.getElem?_eq_getElem hj] at h
    cases hx : out[j] with
    | none => simp [hx] at h
    | some x => exact ⟨x,rfl⟩
  obtain ⟨ev,hv,hvl⟩ := traverse ok
  exact ⟨out,ev,ho,hv,hvl.trans hs⟩

end Pcs


#assert_axioms Pcs.placed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.aligned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
