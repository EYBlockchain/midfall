import Midfall.Compiler.Coverage.Pcs.Collect

/-! No out-of-range remaps in verifier sort order. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

variable {s : IntermediateSets}

theorem sort_perm {α : Type} (lt : α → α → Bool) (xs : List α) :
    List.Perm (insertionSortBy lt xs) xs := by
  have hs (x : α) (ys : List α) :
      List.Perm (insertionSortBy.insert lt x ys) (x :: ys) := by
    induction ys with
    | nil => exact .refl _
    | cons y ys ih =>
      rw [insertionSortBy.insert]
      split
      · exact (ih.cons _).trans (.swap ..)
      · exact .refl _
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (hs _ _).trans (ih.cons _)

def remap (ord : List Nat) (acc : List Nat) (j : Nat) := do
  let i ← listGetMut ord j "proofs/solidity-verifier/src/lowering/kzg/mod.rs:524"
  listSetMut acc i j "proofs/solidity-verifier/src/lowering/kzg/mod.rs:525"

def update (m : List Nat) (c : CommitmentEntry) : Except Fault CommitmentEntry := do
  let i ← listGetMut m c.setIndex "proofs/solidity-verifier/src/lowering/kzg/mod.rs:533"
  pure {c with setIndex := i}

theorem sorted (h : Bounded s) : ∃ out, sortSets s = .ok out ∧
    out.pointSets.length = s.pointSets.length := by
  let n := s.pointSets.length
  let ord := insertionSortBy (lenIndexLt (s.pointSets.map List.length)) (List.range n)
  have hp : ord.Perm (List.range n) := sort_perm _ _
  have hb (i : Nat) (hi : i ∈ ord) : i < n := List.mem_range.mp (hp.mem_iff.mp hi)
  have h1 : ∃ m, (List.range ord.length).foldlM (remap ord) (List.replicate n 0) = .ok m ∧
      m.length = n := by
    refine fold (P := fun m : List Nat => m.length = n) ?_ (List.length_replicate ..)
    intro acc j ha hj
    have hj' := List.mem_range.mp hj
    have hi := hb ord[j] (List.getElem_mem hj')
    refine ⟨_,consume (listGetMut_eq_ok _ _ _ hj') (put _ _ _ _ (ha.symm ▸ hi)),?_⟩
    exact (List.length_set ..).trans ha
  obtain ⟨m,hm,hl⟩ := h1
  have ok (i : Nat) (hi : i ∈ ord) :
      ∃ ps, listGetMut s.pointSets i "proofs/solidity-verifier/src/lowering/kzg/mod.rs:528" = .ok ps :=
    ⟨_,listGetMut_eq_ok _ _ _ (hb i hi)⟩
  obtain ⟨ps,hp',hlen⟩ := traverse ok
  have next (c : CommitmentEntry) (hc : c ∈ s.commitments) :
      ∃ u, update m c = .ok u := by
    have hk : c.setIndex < m.length := (h c hc).trans_le hl.symm.le
    exact ⟨{c with setIndex := m[c.setIndex]},consume (listGetMut_eq_ok _ _ _ hk) rfl⟩
  obtain ⟨cs,hc,_⟩ := traverse next
  refine ⟨⟨cs,ps⟩,?_,hlen.trans (hp.length_eq.trans List.length_range)⟩
  unfold sortSets
  exact consume hm (consume hp' (consume hc rfl))

end Pcs


#assert_axioms Pcs.sort_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.sorted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
