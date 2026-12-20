import Midfall.Compiler.Coverage.WriteZ
import Midfall.Compiler.Coverage.WriteLookup
import Midfall.Compiler.Coverage.WriteQueries

/-! The full schedule fills exactly the three remaining evaluation vectors. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Allocation

variable {f : Nat → Cell} {start : Nat} {s : Streams}
  {st out : DataEvalSlots} {xs ys : List EvalRead}

def zPart (s : Streams) (f : Nat → Cell) :=
  (List.range s.sets).map (zAt s f (queries s).length)

def lStart (s : Streams) := (queries s).length + Streams.zCount s.sets

def lPart (s : Streams) (f : Nat → Cell) := results f (lStart s) s.chunks

def tStart (s : Streams) := lStart s + (s.chunks.sum + 3*s.chunks.length)

def tPart (s : Streams) (f : Nat → Cell) := span f (tStart s) s.trash

def filled (s : Streams) (f : Nat → Cell) : DataEvalSlots :=
  { tables s f with
    permutationZSlots := (zPart s f).map zReady
    lookupSlots := (lPart s f).map lookupReady
    trashcanSlots := (tPart s f).map some }

theorem walk_all (h : Fresh s) (f : Nat → Cell) :
    walk f 0 (empty s) s.evals = .ok (filled s f) := by
  change walk f 0 (empty s) (queries s ++ ((List.range s.sets).map s.zReads).flatten ++
    (s.indexed.map Streams.lReads).flatten ++ (List.range s.trash).map EvalRead.trash) = _
  rw [List.append_assoc,List.append_assoc,walk_append (query_walk h f),Nat.zero_add]
  rw [walk_append (zWritten (s := s) (st := tables s f) rfl),s.z_reads]
  rw [walk_append (lookupWritten (s := s) (st :=
    {tables s f with permutationZSlots := ((List.range s.sets).map (zAt s f (queries s).length)).map zReady}) rfl),s.lookup_reads]
  exact trashWritten rfl

theorem unlock {α β : Type} {pack : α → β} {g : Nat × β → Except Fault α}
    (good : ∀ i a, g (i,pack a) = .ok a) (vs : List α) :
    ((List.range (vs.map pack).length).zip (vs.map pack)).mapM g = .ok vs := by
  rw [List.length_map,List.range_eq_range']
  generalize 0 = start
  induction vs generalizing start with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,List.range'_succ,List.map_cons,List.zip_cons_cons,List.mapM_cons,
      good,ih]
    rfl

theorem unlock_lookup (row : LookupResult) :
    (let x := lookupReady row
     ((List.range x.2.1.length).zip x.2.1).mapM fun (_chunk,helper) =>
      match helper with
      | some w => Except.ok w
      | none => Except.error (Fault.panic
          "proofs/solidity-verifier/src/lowering/encoding/mod.rs:504")) = .ok row.2.1 := by
  exact unlock (pack := some) (fun _ _ => rfl) _

end Allocation


#assert_axioms Allocation.walk_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.unlock [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.unlock_lookup [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
