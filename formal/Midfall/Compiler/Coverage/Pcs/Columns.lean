import Midfall.Compiler.Coverage.Pcs.Presence

/-! Resolution of the five direct column query families. -/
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



theorem advice_link (hq : q ∈ s.adviceQ) (hi : q.column < s.adv) :
    Linked s (result s v m) (.advice q) := by
  let d := result s v m
  have hl : d.adviceComms.length = s.adv := by simp only [d,result,List.length_map,List.length_range]
  obtain ⟨p,hp⟩ := bound (xs := d.adviceComms) (hi.trans_eq hl.symm)
  have he : ∃ e, hashMapGet d.adviceEvals q.tuple = some e :=
    found (xs := s.adviceQ.map QueryKey.tuple) (List.mem_map_of_mem hq) (cells m) (s.committed.length)
  obtain ⟨e,he⟩ := he
  refine link (v := e) (r := q.rotation) (p := p) ?_ hp rfl
  change queryFromPlan _ _ d = _
  rw [queryFromPlan]
  refine consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:229") ?_
  rw [he]; rfl

theorem committedInstance_link (hq : q ∈ s.committed) (hi : q.column < 1) :
    Linked s (result s v m) (.committedInstance q) := by
  let d := result s v m
  have hl : d.committedInstanceComms.length = 1 := by rfl
  obtain ⟨p,hp⟩ := bound (xs := d.committedInstanceComms) (hi.trans_eq hl.symm)
  have he : ∃ e, hashMapGet d.committedInstanceEvals q.tuple = some e :=
    found (xs := s.committed.map QueryKey.tuple) (List.mem_map_of_mem hq) (cells m) (0)
  obtain ⟨e,he⟩ := he
  refine link (v := e) (r := q.rotation) (p := p) ?_ hp rfl
  change queryFromPlan _ _ d = _
  rw [queryFromPlan]
  refine consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:237") ?_
  rw [he]; rfl

theorem fixed_link (hq : q ∈ s.ordinary) (hi : q.column < s.fixed) :
    Linked s (result s v m) (.fixed q) := by
  let d := result s v m
  have hl : d.fixedComms.length = s.fixed := by simp only [d,result,points,takeIter,List.length_map,List.length_range]
  obtain ⟨p,hp⟩ := bound (xs := d.fixedComms) (hi.trans_eq hl.symm)
  have he : ∃ e, hashMapGet d.fixedEvals q.tuple = some e :=
    found (xs := s.ordinary.map QueryKey.tuple) (List.mem_map_of_mem hq) (cells m) (s.committed.length+s.adviceQ.length)
  obtain ⟨e,he⟩ := he
  refine link (v := e) (r := q.rotation) (p := p) ?_ hp rfl
  change queryFromPlan _ _ d = _
  rw [queryFromPlan]
  refine consume (read hp "proofs/solidity-verifier/src/lowering/kzg/mod.rs:277") ?_
  rw [he]; rfl

theorem common_link {c : Column} (hc : c ∈ s.columns) :
    Linked s (result s v m) (.permutationCommon c) := by
  let d := result s v m
  have hp : ∃ p, hashMapGet d.permutationComms c = some p ∧
      (d.permutationComms.map Prod.snd)[s.columns.idxOf c]? = some p :=
    sigma_point (bs := points (sigma v m) s.columns.length) hc (by simp [points,takeIter])
  have he : ∃ e, hashMapGet d.permutationEvals c = some e :=
    found hc (cells m) (s.committed.length+s.adviceQ.length+s.ordinary.length)
  obtain ⟨p,hp,ha⟩ := hp
  obtain ⟨e,he⟩ := he
  refine link (p := p) (v := e) (r := 0) ?_ ha rfl
  change queryFromPlan _ _ d = _
  simp only [queryFromPlan,hp,he]
  rfl

theorem lin_link (s : Streams) (d : Data) : Linked s d .linearization :=
  link (v := d.computedQuotientEval) (p := d.computedQuotientComm) (r := 0) rfl rfl rfl

end Pcs


#assert_axioms Pcs.advice_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.committedInstance_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.fixed_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.common_link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.lin_link [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
