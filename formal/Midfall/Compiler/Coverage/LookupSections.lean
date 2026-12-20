import Midfall.Compiler.Coverage.TakeSection

/-! Helpers are followed by one accumulator for every lookup, including empty rows. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.Generator.ProofCalldataLayout

namespace WirePlan

variable {p : ProtocolPlan} {i n : Nat} {c : CommitmentRead}
  {xs ys : List CommitmentRead}

abbrev Row := ProofLookupCommitmentsLayout
abbrev LookupState := List Row × Nat × Nat

def step (p : ProtocolPlan) (st : LookupState) (pair : Nat × Nat) :
    Except Fault LookupState := do
  let (rows, readIdx, cursor) := st
  let (lookup, chunks) := pair
  let (helpers, readIdx, cursor) ←
    ProofCalldataLayout.takeCommitmentSection p readIdx cursor
      CommitmentRead.lookupHelper chunks "lookup helper"
  let (accumulator, readIdx, cursor) ←
    ProofCalldataLayout.takeCommitmentSection p readIdx cursor
      CommitmentRead.lookupAccumulator 1 "lookup accumulator"
  Except.ok (rows ++ [{ lookup := lookup, helpers := helpers,
                        accumulator := accumulator }], readIdx, cursor)

def look (cs : List Nat) : List CommitmentRead :=
  (cs.map fun n => List.replicate n CommitmentRead.lookupHelper ++
    [CommitmentRead.lookupAccumulator]).flatten

def row (j cursor size : Nat) : Row :=
  { lookup := j
    helpers := ProofSection.new cursor size g1Bytes
    accumulator := ProofSection.new (cursor + size * g1Bytes) 1 g1Bytes }

def rows : List (Nat × Nat) → Nat → List Row
  | [],_ => []
  | (j,n)::ps,c => row j c n :: rows ps (c + n * g1Bytes + 1 * g1Bytes)

theorem row_count (ps : List (Nat × Nat)) (cursor : Nat) :
    ((rows ps cursor).map (fun x => x.helpers.itemCount + x.accumulator.itemCount)).sum =
      (ps.map Prod.snd).sum + ps.length := by
  induction ps generalizing cursor with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨j,n⟩
    simp only [rows,List.map_cons,List.sum_cons,ih,List.length_cons,row,ProofSection.new]
    omega

theorem step_ok (j n cursor : Nat) (acc : List Row)
    (h : p.proof.commitments.drop i = List.replicate n .lookupHelper ++
      .lookupAccumulator :: xs) :
    step p (acc,i,cursor) (j,n) =
      .ok (acc ++ [row j cursor n],i+n+1,cursor+n*g1Bytes+1*g1Bytes) := by
  have h' : p.proof.commitments.drop (i+n) =
      List.replicate 1 .lookupAccumulator ++ xs := advance_repeat h
  simp only [step,take_ok h,take_ok h',bind,Except.bind]
  rfl

theorem lookup_read (ps : List (Nat × Nat)) (cursor : Nat) (acc : List Row)
    (h : p.proof.commitments.drop i = look (ps.map Prod.snd) ++ xs) :
    ps.foldlM (step p) (acc,i,cursor) =
      .ok (acc ++ rows ps cursor,i + (look (ps.map Prod.snd)).length,
        cursor + (look (ps.map Prod.snd)).length * g1Bytes) := by
  induction ps generalizing i cursor acc with
  | nil => simp [look,rows]; rfl
  | cons pr ps ih =>
    rcases pr with ⟨j,n⟩
    have hd : look ((j,n)::ps |>.map Prod.snd) =
        List.replicate n .lookupHelper ++ .lookupAccumulator :: look (ps.map Prod.snd) := by
      simp [look]
    rw [hd,List.append_assoc,List.cons_append] at h
    have h' : p.proof.commitments.drop (i+n+1) = look (ps.map Prod.snd) ++ xs := by
      rw [← List.drop_drop,advance_repeat h]
      rfl
    rw [List.foldlM_cons,step_ok j n cursor acc h]
    change ps.foldlM (step p) _ = _
    rw [ih _ _ h',hd]
    simp only [rows,List.append_assoc,List.singleton_append,List.length_append,
      List.length_replicate,List.length_cons,Nat.add_mul,Nat.one_mul]
    congr 3 <;> omega

theorem scheduled (s : Streams) (cursor : Nat) (h : s.plan.proof.commitments.drop i =
    look s.chunks ++ xs) :
    s.indexed.foldlM (step s.plan) ([],i,cursor) =
      .ok (rows s.indexed cursor,i + (look s.chunks).length,
        cursor + (look s.chunks).length * g1Bytes) := by
  have eq := lookup_read (p := s.plan) (i := i) (xs := xs) s.indexed cursor []
    (by rw [s.indexed_snd]; exact h)
  simpa only [s.indexed_snd,List.nil_append] using eq

end WirePlan


#assert_axioms WirePlan.row_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.step_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.lookup_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms WirePlan.scheduled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
