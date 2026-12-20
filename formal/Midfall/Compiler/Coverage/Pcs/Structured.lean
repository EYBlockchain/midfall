import Midfall.Compiler.Coverage.Pcs.Columns

/-! All structured query reads from Data.new, including the optional final product evaluation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}

open Allocation
variable {vk : Key} {n i j b : Nat} {cs : Array Nat}
  {m : VerifierMemoryLayout} {v : Halo2VerifyingKey}
  {q : QueryKey} {g : Nat → Allocation.Cell} {ys : List Nat}


theorem lookup_at (h : s.chunks[i]? = some j) :
    ∃ z, (result s v m).lookupEvals[i]? = some z ∧ z.2.1.length = j := by
  refine index_map (f := fun z : LookupResult => z.2.1.length) ?_
  change ((results (cells m) (lStart s) s.chunks).map _)[i]? = _
  rw [l_widths]; exact h

theorem mult_link (h : s.chunks[i]? = some j) :
    Linked s (result s v m) (.lookupMultiplicity i) := by
  obtain ⟨z,hz,_⟩ := lookup_at (v := v) (m := m) h
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  obtain ⟨p,hp⟩ := bound (xs := (result s v m).lookupMComms) (i := i)
    (by simpa [result,points,takeIter] using hi)
  refine link (p := p) (v := z.1) (r := 0) ?_ hp rfl
  rw [queryFromPlan]
  exact consume (read hz "proofs/solidity-verifier/src/lowering/kzg/mod.rs:257") (consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:258") rfl)

theorem acc_link (h : s.chunks[i]? = some j) {r : Int} (hr : r = 0 ∨ r = 1) :
    Linked s (result s v m) (.lookupAccumulator i r) := by
  obtain ⟨z,hz,_⟩ := lookup_at (v := v) (m := m) h
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  obtain ⟨p,hp⟩ := bound (xs := (result s v m).lookupZComms) (i := i)
    (by simpa [result,points,takeIter] using hi)
  rcases hr with rfl|rfl
  · refine link (p := p) (v := z.2.2.1) (r := 0) ?_ hp rfl
    rw [queryFromPlan]
    exact consume (read hz "proofs/solidity-verifier/src/lowering/kzg/mod.rs:265")
      (consume (v := z.2.2.1) rfl (consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:271") rfl))
  · refine link (p := p) (v := z.2.2.2) (r := 1) ?_ hp rfl
    rw [queryFromPlan]
    exact consume (read hz "proofs/solidity-verifier/src/lowering/kzg/mod.rs:265")
      (consume (v := z.2.2.2) rfl (consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:271") rfl))

theorem helper_link {k : Nat} (h : s.chunks[i]? = some j) (hk : k < j) :
    Linked s (result s v m) (.lookupHelper i k) := by
  let d := result s v m
  obtain ⟨z,hz,hlen⟩ := lookup_at (v := v) (m := m) h
  have h₁ : (d.lookupHelperComms.map List.length)[i]? = some j := by
    change ((helperPoints s.chunks m.lookupHelperCommsMptrBase).map _)[i]? = _
    rw [helpers]; exact h
  obtain ⟨ps,hps,hs⟩ := index_map h₁
  obtain ⟨p,hp⟩ := bound (xs := ps) (i := k) (hk.trans_eq hs.symm)
  obtain ⟨e,he⟩ := bound (xs := z.2.1) (i := k) (hk.trans_eq hlen.symm)
  refine link (p := p) (v := e) (r := 0) ?_ ?_ rfl
  · rw [queryFromPlan]
    exact consume (read hz "proofs/solidity-verifier/src/lowering/kzg/mod.rs:261") (consume (read hps "proofs/solidity-verifier/src/lowering/kzg/mod.rs:262")
      (consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:262") (consume (read he "proofs/solidity-verifier/src/lowering/kzg/mod.rs:262") rfl)))
  · change d.lookupHelperComms[i]?.bind (·[k]?) = _
    rw [hps]; exact hp

theorem trash_link (h : i < s.trash) : Linked s (result s v m) (.trash i) := by
  obtain ⟨p,hp⟩ := bound (xs := (result s v m).trashcanComms) (i := i)
    (by simpa [result,points,takeIter] using h)
  obtain ⟨e,he⟩ := bound (xs := (result s v m).trashcanEvals) (i := i)
    (by simpa [result,tPart,Allocation.span] using h)
  refine link (p := p) (v := e) (r := 0) ?_ hp rfl
  rw [queryFromPlan]
  exact consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:274") (consume (read he "proofs/solidity-verifier/src/lowering/kzg/mod.rs:274") rfl)

theorem z_link (h : i < s.sets) {k : PermutationZEval} (hk : k = .last → i+1 ≠ s.sets) :
    Linked s (result s v m) (.permutationZ i k) := by
  let z := zAt s (cells m) (Allocation.queries s).length i
  have hz : (result s v m).permutationZEvals[i]? = some z := by
    change (zPart s (cells m))[i]? = _
    rw [zPart,List.getElem?_map,List.getElem?_range h]; rfl
  obtain ⟨p,hp⟩ := bound (xs := (result s v m).permutationZComms) (i := i)
    (by simpa [result,points,takeIter] using h)
  cases k with
  | cur =>
    refine link (p := p) (v := z.1) (r := 0) ?_ hp rfl
    rw [queryFromPlan]
    exact consume (read hz "proofs/solidity-verifier/src/lowering/kzg/mod.rs:245")
      (consume (v := ((0 : Int),z.1)) rfl (consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:254") rfl))
  | next =>
    refine link (p := p) (v := z.2.1) (r := 1) ?_ hp rfl
    rw [queryFromPlan]
    exact consume (read hz "proofs/solidity-verifier/src/lowering/kzg/mod.rs:245")
      (consume (v := ((1 : Int),z.2.1)) rfl (consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:254") rfl))
  | last =>
    let e := cells m ((Allocation.queries s).length + 3*i + 2)
    have he : z.2.2 = some e := by
      simp [z,zAt,zResult,e,bne_iff_ne.mpr (hk rfl)]
    refine link (p := p) (v := e) (r := s.rotation) ?_ hp rfl
    rw [queryFromPlan]
    refine consume (read hz "proofs/solidity-verifier/src/lowering/kzg/mod.rs:245") ?_
    rcases hz' : z with ⟨x,y,last⟩
    rw [hz'] at he
    simp only at he
    subst last
    exact consume (v := (s.rotation,e)) rfl (consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:254") rfl)

end Pcs


#assert_axioms Pcs.lookup_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.mult_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.acc_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.helper_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.trash_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.z_link [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
