import Midfall.Compiler.Coverage.Write

/-! Write each permutation rotation at its exact reversed-evaluation address. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Allocation

variable {f : Nat → Cell} {start : Nat} {s : Streams}
  {st out : DataEvalSlots} {xs ys : List EvalRead}

abbrev ZSlot := Option Cell × Option Cell × Option Cell
abbrev ZResult := Cell × Cell × Option Cell

def zReady (r : ZResult) : ZSlot := (some r.1, some r.2.1, r.2.2)
def emptyZ : ZSlot := (none,none,none)

def zResult (f : Nat → Cell) (a : Nat) (last : Bool) : ZResult :=
  (f a,f (a+1),if last then some (f (a+2)) else none)

def zAt (s : Streams) (f : Nat → Cell) (start i : Nat) : ZResult :=
  zResult f (start+3*i) (i+1 != s.sets)

theorem write_z (pre rest : List ZSlot) (h : st.permutationZSlots = pre ++ emptyZ :: rest) :
    walk f start st (s.zReads pre.length) = .ok { st with
      permutationZSlots := pre ++ zReady (zResult f start (pre.length+1 != s.sets)) :: rest } := by
  unfold Streams.zReads
  by_cases hc : (pre.length+1 != s.sets) = true
  · simp only [hc,ite_true,List.cons_append,List.nil_append,walk_cons,write,h,get_here,set_here,
      bind,Except.bind,walk_nil]
    simp [zReady,zResult]
  · simp only [ite_eq_right hc,List.cons_append,List.nil_append,walk_cons,write,h,get_here,set_here,
      bind,Except.bind,walk_nil]
    simp only [zReady,zResult,ite_eq_right hc,emptyZ]

theorem zLength {n : Nat} (hn : n < s.sets) :
    ((List.range n).map s.zReads).flatten.length = 3*n := by
  rw [List.length_flatten,List.map_map]
  have he : (List.range n).map (List.length ∘ s.zReads) = (List.range n).map fun _ => 3 := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    have hc : (i+1 != s.sets) = true := bne_iff_ne.mpr (by omega)
    simp [Function.comp,Streams.zReads,hc]
  rw [he,List.map_const',List.length_range,List.sum_replicate,smul_eq_mul,mul_comm]

def zTable (s : Streams) (f : Nat → Cell) (a count : Nat) :=
  ((List.range count).map (zAt s f a)).map zReady ++ List.replicate (s.sets-count) emptyZ

theorem zPrefix {n : Nat} (hn : n ≤ s.sets)
    (hi : st.permutationZSlots = List.replicate s.sets emptyZ) :
    walk f start st ((List.range n).map s.zReads).flatten =
      .ok {st with permutationZSlots := zTable s f start n} := by
  induction n with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.flatten_nil,walk_nil,zTable,Nat.sub_zero,
      List.nil_append,← hi]
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.flatten_append,List.map_singleton,
      List.flatten_cons,List.flatten_nil,List.append_nil,walk_append (ih (by omega)),
      zLength (by omega)]
    let pre := ((List.range n).map (zAt s f start)).map zReady
    have he : pre.length = n := by simp [pre]
    have hx : zTable s f start n = pre ++ emptyZ :: List.replicate (s.sets-(n+1)) emptyZ := by
      unfold zTable
      rw [show s.sets-n = s.sets-(n+1)+1 by omega,List.replicate_succ]
    have hw := write_z (st := {st with permutationZSlots := zTable s f start n}) (s := s)
      (f := f) (start := start+3*n) pre _ hx
    rw [he] at hw
    rw [hw]
    simp only [zTable,List.range_succ,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append,pre,zAt]

theorem zWritten (hi : st.permutationZSlots = List.replicate s.sets emptyZ) :
    walk f start st ((List.range s.sets).map s.zReads).flatten =
      .ok {st with permutationZSlots := ((List.range s.sets).map (zAt s f start)).map zReady} := by
  rw [zPrefix (Nat.le_refl _) hi]
  simp [zTable]

end Allocation


#assert_axioms Allocation.write_z [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.zLength [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.zPrefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.zWritten [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
