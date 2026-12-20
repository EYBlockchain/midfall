import Midfall.Compiler.Coverage.Pcs.ZOrder
import Midfall.LoweringV3.UpstreamSets

/-! Totality of contiguous permutation reads, writes and final equality guards. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {is : List Nat}


def locations (s : Streams) :=
  (List.range (block s (List.range s.sets)).length).map (fun j => (leading s).length + j)

theorem z_locations (s : Streams) :
    (((List.range s.pcs.length).zip s.pcs).filterMap
      fun x => if isPermutationZSource x.2 then some x.1 else none) = locations s := by
  rw [layout]
  exact Midfall.LoweringV3.filterMap_zip_range_append_block _ _ _ _ (z_before s) (z_only _ _) (z_after s)

theorem consecutive (s : Streams) :
    ((locations s).zip (locations s).tail).all (fun p => p.2 == p.1 + 1) = true := by
  suffices ∀ a n : Nat, let xs := (List.range n).map (a + ·); (xs.zip xs.tail).all (fun p => p.2 == p.1 + 1) = true from this _ _
  intro a n
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h (n a : Nat) : (List.range (n+1)).map (a+·) = a :: (List.range n).map (a+1+·) := by
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
      congr 1
      exact List.map_congr_left fun j _ => by dsimp; omega
    dsimp only
    rw [h]
    specialize ih (a+1)
    cases n with
    | zero => rfl
    | succ n =>
      dsimp only at ih
      rw [h] at ih ⊢
      simpa only [List.tail_cons,List.zip_cons_cons,List.all_cons,beq_self_eq_true,
        Bool.true_and] using ih

theorem inspected (s : Streams) :
    (locations s).mapM (fun i => listGetMut s.pcs i "proofs/solidity-verifier/src/lowering/kzg/mod.rs:158") =
    .ok (block s (List.range s.sets)) := by
  rw [layout]
  exact Midfall.LoweringV3.mapM_get_consecutive _ _ _ _

theorem replaced (s : Streams) :
    ((locations s).zip (swept s (List.range s.sets))).foldlM
      (fun acc p => listSetMut acc p.1 p.2 "proofs/solidity-verifier/src/lowering/kzg/mod.rs:190") s.pcs = .ok (ZData.permuted s) := by
  have hl := (rearrange s (List.range s.sets)).length_eq
  rw [layout,locations,← hl]
  exact Midfall.LoweringV3.foldlM_set_consecutive _ _ _ _ _ hl

theorem word_eq (x : Generator.Word) : wordBeq x x = true := by
  exact (ec_true ⟨x.ptr⟩ _).mpr rfl

theorem word_list_eq (xs : List Generator.Word) : wordListBeq xs xs = true := by
  have ha : (xs.zip xs).all (fun p => wordBeq p.1 p.2) = true := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [word_eq,ih]
  exact Bool.and_eq_true_iff.mpr ⟨by simp,ha⟩

def compareEntries (gs us : List CommitmentEntry) : Except Fault Unit := do
  for (g,u) in gs.zip us do
    unless g.setIndex == u.setIndex && ecPointBeq g.comm u.comm && wordListBeq g.evals u.evals do
      throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:214")

theorem compared (cs : List CommitmentEntry) : compareEntries cs cs = .ok () := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold compareEntries at *
    simp only [List.zip_cons_cons,List.forIn_cons,beq_self_eq_true,
      (ec_true c.comm c.comm).mpr rfl,word_list_eq,Bool.and_self,ite_true]
    exact ih

end Pcs


#assert_axioms Pcs.z_locations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.consecutive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.inspected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.replaced [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.word_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.word_list_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.compared [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
