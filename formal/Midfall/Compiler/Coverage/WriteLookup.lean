import Midfall.Compiler.Coverage.WriteRange

/-! Exact values for each multiplicity, helper, current and next evaluation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Allocation

variable {f : Nat → Cell} {start : Nat} {s : Streams}
  {st out : DataEvalSlots} {xs ys : List EvalRead}

abbrev LookupResult := Cell × List Cell × Cell × Cell

def lookupReady (r : LookupResult) : LookupEvalSlots :=
  (some r.1,r.2.1.map some,some r.2.2.1,some r.2.2.2)

def emptyL (n : Nat) : LookupEvalSlots := (none,List.replicate n none,none,none)

def lookupAt (f : Nat → Cell) (a n : Nat) : LookupResult :=
  (f a,span f (a+1) n,f (a+(1+n)),f (a+(1+n)+1))

def results (f : Nat → Cell) : Nat → List Nat → List LookupResult
  | _,[] => []
  | a,n::ns => lookupAt f a n :: results f (a+(n+3)) ns

theorem write_lookup (pre rest : List LookupEvalSlots) (n : Nat)
    (h : st.lookupSlots = pre ++ emptyL n :: rest) :
    walk f start st (Streams.lReads (pre.length,n)) =
      .ok {st with lookupSlots := pre ++ lookupReady (lookupAt f start n) :: rest} := by
  have he : walk f start st ([EvalRead.lookupMultiplicity pre.length] ++
      (List.range n).map (EvalRead.lookupHelper pre.length)) =
      .ok (inLookup st pre rest (f start) ((span f (start+1) n).map some)) := by
    simp only [List.singleton_append,walk_cons,write,h,get_here,set_here,bind,Except.bind]
    exact helpersWritten pre rest _ n
  unfold Streams.lReads
  rw [walk_append he]
  simp only [List.length_append,List.length_singleton,List.length_map,List.length_range,
    walk_cons,inLookup,write,get_here,set_here,bind,Except.bind,walk_nil,
    show (0 == (0:Int)) = true from rfl, show (1 == (0:Int)) = false from rfl,
    show (1 == (1:Int)) = true from rfl,Bool.false_eq_true,ite_true,ite_false]
  rfl

theorem lookupSuffix (pre : List LookupEvalSlots) (cs : List Nat)
    (hi : st.lookupSlots = pre ++ cs.map emptyL) :
    walk f start st (((List.range' pre.length cs.length).zip cs).map Streams.lReads).flatten =
      .ok {st with lookupSlots := pre ++ (results f start cs).map lookupReady} := by
  induction cs generalizing pre st start with
  | nil =>
    simp only [List.length_nil,List.range'_zero,List.zip_nil_left,List.map_nil,List.flatten_nil,
      walk_nil,results,List.append_nil]
    simp only [List.map_nil,List.append_nil] at hi
    rw [←hi]
  | cons n ns ih =>
    rw [List.map_cons] at hi
    rw [List.length_cons,List.range'_succ,List.zip_cons_cons,List.map_cons,List.flatten_cons,
      walk_append (write_lookup pre _ n hi)]
    let x := lookupReady (lookupAt f start n)
    have hx := ih (st := {st with lookupSlots := pre ++ x :: ns.map emptyL})
      (start := start+(n+3)) (pre ++ [x]) (by simp)
    simp only [List.length_append,List.length_singleton,List.append_assoc,List.singleton_append] at hx
    have hl : (Streams.lReads (pre.length,n)).length = n+3 := by simp [Streams.lReads]
    rw [hl,hx]
    rfl

theorem lookupWritten (hi : st.lookupSlots = s.chunks.map emptyL) :
    walk f start st (s.indexed.map Streams.lReads).flatten =
      .ok {st with lookupSlots := (results f start s.chunks).map lookupReady} := by
  have h := lookupSuffix (start := start) (f := f) [] s.chunks hi
  simpa only [List.length_nil,List.nil_append,← List.range_eq_range',Streams.indexed] using h

end Allocation


#assert_axioms Allocation.write_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.lookupSuffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.lookupWritten [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
