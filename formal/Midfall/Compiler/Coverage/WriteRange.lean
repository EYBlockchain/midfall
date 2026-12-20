import Midfall.Compiler.Coverage.Write

/-! Total in-place filling of indexed helper and trash evaluations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Allocation

variable {f : Nat → Cell} {start : Nat} {s : Streams}
  {st out : DataEvalSlots} {xs ys : List EvalRead}

def span (f : Nat → Cell) (base count : Nat) :=
  (List.range count).map fun i => f (base+i)

def region (f : Nat → Cell) (base count n : Nat) :=
  (span f base n).map some ++ List.replicate (count-n) none

theorem visit (read : Nat → EvalRead) (table : List (Option Cell) → DataEvalSlots)
    (step : ∀ pre post v, write (table (pre ++ none :: post)) (read pre.length,v) =
      .ok (table (pre ++ some v :: post))) (count : Nat) :
    walk f start (table (List.replicate count none)) ((List.range count).map read) =
      .ok (table ((span f start count).map some)) := by
  suffices aux : ∀ n ≤ count,
      walk f start (table (List.replicate count none)) ((List.range n).map read) =
        .ok (table (region f start count n)) by
    simpa [region] using aux count le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    let pre := (span f start n).map some
    have he : pre.length = n := by simp [pre,span]
    have hs : region f start count n = pre ++ none :: List.replicate (count-(n+1)) none := by
      unfold region
      rw [show count-n = count-(n+1)+1 by omega,List.replicate_succ]
    rw [List.range_succ,List.map_append,walk_append (ih (by omega)),hs,List.length_map,
      List.length_range,List.map_singleton,walk_cons]
    have hw := step pre (List.replicate (count-(n+1)) none) (f (start+n))
    rw [he] at hw
    rw [hw]
    simp only [bind,Except.bind,walk_nil,region,span,pre,List.range_succ,List.map_append,
      List.map_singleton,List.append_assoc,List.singleton_append]

theorem trashWritten {n : Nat} (hi : st.trashcanSlots = List.replicate n none) :
    walk f start st ((List.range n).map EvalRead.trash) =
      .ok {st with trashcanSlots := (span f start n).map some} := by
  let table := fun a => {st with trashcanSlots := a}
  have hs : st = table (List.replicate n none) := by rw [←hi]
  conv => lhs; arg 3; rw [hs]
  apply visit
  intro pre post v
  simp only [table,write,get_here,set_here,bind,Except.bind]

def inLookup (st : DataEvalSlots) (pre rest : List LookupEvalSlots)
    (m : Cell) (a : List (Option Cell)) : DataEvalSlots :=
  {st with lookupSlots := pre ++ (some m,a,none,none) :: rest}

theorem helpersWritten (pre rest : List LookupEvalSlots) (m : Cell) (n : Nat) :
    walk f start (inLookup st pre rest m (List.replicate n none))
      ((List.range n).map (EvalRead.lookupHelper pre.length)) =
      .ok (inLookup st pre rest m ((span f start n).map some)) := by
  apply visit
  intro l r v
  simp only [inLookup,write,get_here,set_here,bind,Except.bind]

end Allocation


#assert_axioms Allocation.visit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.trashWritten [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.helpersWritten [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
