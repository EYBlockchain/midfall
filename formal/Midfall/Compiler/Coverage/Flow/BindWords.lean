import Midfall.Compiler.Coverage.Flow.BindInputs

/-! Permutation, lookup and trash argument terms flatten to consecutive input words. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Bind
open Weights (setWords lookupWords)
variable (f : Nat → Vm.Term) (i n : Nat) (ns : List Nat)

theorem z_prefix {m : Nat} (h : n < m) :
    ((List.range n).map fun j => zTerm f (i+3*j) (j+1 != m)).flatMap setWords =
      run f i (3*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.flatMap_append,ih (by omega),
      show 3*(n+1) = 3*n+3 by omega,run_add]
    have he : (n+1 != m) = true := by simp [Nat.ne_of_lt h]
    simp only [List.map_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,he,
      zTerm,setWords,↓reduceIte,Option.toList_some,run_succ,run_zero]

theorem z_words : (zTerms f i n).flatMap setWords = run f i (Streams.zCount n) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [zTerms,List.range_succ,List.map_append,List.flatMap_append,z_prefix f i n (by omega),
      show Streams.zCount (n+1) = 3*n+2 by simp [Streams.zCount]; omega,run_add]
    simp [zTerm,setWords,run_succ,run_zero]

theorem z_lengths :
    (zTerms f i n).map (fun z => (setWords z).length) =
      (List.range n).map (Weights.setWidth n) := by
  rw [zTerms,List.map_map]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  by_cases h : j+1 = n
  · simp [zTerm,setWords,h,Weights.setWidth,show ¬j<n-1 by omega]
  · simp [zTerm,setWords,h,Weights.setWidth,show j<n-1 by omega]

theorem l_words : (lTerms f i ns).flatMap lookupWords =
    run f i (ns.sum + 3*ns.length) := by
  induction ns generalizing i with
  | nil => rfl
  | cons n ns ih =>
    rw [lTerms,List.flatMap_cons,ih,List.sum_cons,List.length_cons,
      show n+ns.sum+3*(ns.length+1) = (n+3)+(ns.sum+3*ns.length) by omega, run_add f i (n+3)]
    congr 1
    rw [lookupWords,lTerm,List.toList_toArray,run_succ,run_add f (i+1) n 2,run_succ,
      run_succ,run_zero,show i+1+n = i+(1+n) by omega]

theorem l_lengths :
    (lTerms f i ns).map (fun z => (lookupWords z).length) = ns.map (· + 3) := by
  induction ns generalizing i with
  | nil => rfl
  | cons n ns ih =>
    rw [lTerms,List.map_cons,List.map_cons,ih]
    simp [lTerm,lookupWords,run_length]

theorem l_counts : (lTerms f i ns).map (·.helperEvals.size) = ns := by
  induction ns generalizing i with
  | nil => rfl
  | cons n ns ih => simp [lTerms,ih,lTerm,run_length]

theorem t_words : (tTerms f i n).map (·.trashEval) = run f i n := by
  simp [tTerms,Function.comp_def]

theorem widths {s : Streams} {k : Nat} {l : Vm.Plan}
    (hm : l.meta_ = s.metadata.setNumPointSets k) (delta : Fr r) :
    (readAt s l delta).widths = Vm.declared l := by
  simp only [Inputs.widths,readAt,symbolic,Vm.declared,hm,List.toList_toArray,
    List.size_toArray,l_counts,zTerms,tTerms,List.length_map,List.length_range,run_length]
  rfl

#assert_axioms z_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms l_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms widths [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
