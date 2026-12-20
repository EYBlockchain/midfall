import Midfall.Compiler.Coverage.Pcs.Index

/-! Total construction of aligned commitments and bounded point sets. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs

structure Fits (rs : List Row) (pts : List Int) : Prop where
  sizes : ∀ r ∈ rs, r.2.1.length = r.2.2.length
  distinct : ∀ r ∈ rs, r.2.1.Nodup
  bounded : ∀ r ∈ rs, ∀ i ∈ r.2.1, i < pts.length

def entry (t : Index) : Row → Except Fault CommitmentEntry
  | (comm, is, vs) => do
    let ix := btreeSetFromList natCmp is
    let k ← match btreeMapGet t ix with
      | some i => pure i
      | none => throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:477")
    let a ← (is.zip vs).foldlM (align ix) (List.replicate ix.length none)
    let ev ← a.mapM unwrap
    pure ⟨k,comm,ev⟩

def putSet (pts : List Int) (ps : List (List Int)) : List Nat × Nat → Except Fault (List (List Int))
  | (idx,j) => do
    let rot ← idx.mapM (fun i => listGetMut pts i "proofs/solidity-verifier/src/lowering/kzg/mod.rs:502")
    listSetMut ps j rot "proofs/solidity-verifier/src/lowering/kzg/mod.rs:503"

def assemble (m : List Row × List Int) : Except Fault IntermediateSets := do
  let cs ← m.1.mapM (entry (build m.1))
  let ps ← (build m.1).foldlM (putSet m.2) (List.replicate (build m.1).length [])
  pure ⟨cs,ps⟩

abbrev collect (qs : List Query) := qs.foldlM constructIntermediateSetsImpl.step1Pass ([],[])

theorem impl (qs : List Query) :
    constructIntermediateSetsImpl qs = (collect qs >>= assemble) := by
  rw [constructIntermediateSetsImpl]
  rfl

variable {pts : List Int} {rs : List Row} {t : Index}

theorem Good.putSets (h : Good pts.length t) :
    ∃ ps, t.foldlM (putSet pts) (List.replicate t.length []) = .ok ps ∧ ps.length = t.length := by
  refine fold (P := fun ps : List (List Int) => ps.length = t.length) ?_ (List.length_replicate ..)
  rintro acc ⟨ix,j⟩ ha hx
  obtain ⟨hj,hv⟩ := h.ok _ hx
  have ok (i : Nat) (hi : i ∈ ix) :
      ∃ z, listGetMut pts i "proofs/solidity-verifier/src/lowering/kzg/mod.rs:502" = .ok z :=
    ⟨_,listGetMut_eq_ok _ _ _ (hv i hi)⟩
  obtain ⟨rot,hr,_⟩ := traverse ok
  refine ⟨acc.set j rot, ?_, (List.length_set ..).trans ha⟩
  simp only [putSet]
  exact consume hr (put acc _ _ _ (ha.symm ▸ hj))

def Bounded (s : IntermediateSets) : Prop :=
  ∀ c ∈ s.commitments, c.setIndex < s.pointSets.length

theorem Fits.assembled (h : Fits rs pts) :
    ∃ s, assemble (rs,pts) = .ok s ∧ Bounded s ∧
      s.pointSets.length = (build rs).length ∧ s.pointSets.length ≤ rs.length := by
  obtain ⟨ht,hl,hm⟩ := table (t := []) rs ⟨by simp⟩ h.bounded
  have ok (r : Row) (hr : r ∈ rs) :
      ∃ c, entry (build rs) r = .ok c ∧ c.setIndex < (build rs).length := by
    obtain ⟨i,hi,hj⟩ := ht.get ((hm (key r)).mpr (.inl (List.mem_map_of_mem hr)))
    obtain ⟨a,ev,ha,he,_⟩ := aligned _ _ (h.sizes r hr) (h.distinct r hr)
    rcases r with ⟨c,is,vs⟩
    refine ⟨⟨i,c,ev⟩,?_,hj⟩
    simp only [key] at hi
    simp only [entry,hi]
    exact consume (v := i) rfl (consume ha (consume he rfl))
  obtain ⟨cs,hc,_,hc'⟩ := each (P := fun c : CommitmentEntry => c.setIndex < (build rs).length) ok
  obtain ⟨ps,hp,hp'⟩ := ht.putSets (pts := pts)
  refine ⟨⟨cs,ps⟩,consume hc (consume hp rfl),?_,hp',hp'.le.trans (by simpa using hl)⟩
  intro c hmem
  exact (hc' c hmem).trans_le hp'.symm.le

end Pcs


#assert_axioms Pcs.impl [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Good.putSets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Fits.assembled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
