import Midfall.Compiler.Coverage.Flow.BindRange

/-! Exact symbolic terms read from permutation, lookup, and trash argument allocations. -/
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
open Allocation (zPart lPart tPart lStart tStart)
variable {m : VerifierMemoryLayout} {s : Streams} {k n i : Nat} {xs : List Nat}

def read (w : Allocation.Cell) : Option Vm.Term := (Direct.wordAddress w).map load

def readSet (z : Allocation.ZResult) : Option (Permutation.SetEvaluated Vm.Term) := do
  let last ← match z.2.2 with
    | some w => (read w).map some
    | none => some none
  return ⟨← read z.1,← read z.2.1,last⟩

def readLookup (z : Allocation.LookupResult) : Option (Logup.Evals Vm.Term) := do
  return ⟨← read z.1,(← z.2.1.mapM read).toArray,← read z.2.2.1,← read z.2.2.2⟩

def zTerm (f : Nat → Vm.Term) (i : Nat) (last : Bool) : Permutation.SetEvaluated Vm.Term :=
  ⟨f i,f (i+1),if last then some (f (i+2)) else none⟩

def zTerms (f : Nat → Vm.Term) (i n : Nat) :=
  (List.range n).map fun j => zTerm f (i+3*j) (j+1 != n)

def lTerm (f : Nat → Vm.Term) (i n : Nat) : Logup.Evals Vm.Term :=
  ⟨f i,(run f (i+1) n).toArray,f (i+(1+n)),f (i+(1+n)+1)⟩

def lTerms (f : Nat → Vm.Term) : Nat → List Nat → List (Logup.Evals Vm.Term)
  | _,[] => []
  | i,n::ns => lTerm f i n :: lTerms f (i+(n+3)) ns

def tTerms (f : Nat → Vm.Term) (i n : Nat) : List (Trash.Eval Vm.Term) :=
  (run f i n).map Trash.Eval.mk

theorem read_ok (hm : Vk.Relative.Located m) (i : Nat) :
    read (Allocation.cells m i) = some (term m i) := by
  rw [read,cell_addr hm]; rfl

theorem z_ok (hm : Vk.Relative.Located m) (i : Nat) (last : Bool) :
    readSet (Allocation.zResult (Allocation.cells m) i last) =
      some (zTerm (term m) i last) := by
  cases last <;> simp only [readSet,Allocation.zResult,zTerm,Bool.false_eq_true,↓reduceIte,
    read_ok hm,Option.map_some] <;> rfl

theorem map_ok {α β γ : Type} {f : α → β} {v : β → Option γ} {g : α → γ}
    (h : ∀ a, v (f a) = some (g a)) (xs : List α) : (xs.map f).mapM v = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.mapM_cons,ih,h]; rfl

theorem sets_ok (hm : Vk.Relative.Located m) (s : Streams) :
    (zPart s (Allocation.cells m)).mapM readSet =
      some (zTerms (term m) (Allocation.queries s).length s.sets) := by
  apply map_ok
  intro j
  exact z_ok hm _ _

theorem l_ok (hm : Vk.Relative.Located m) (i n : Nat) :
    readLookup (Allocation.lookupAt (Allocation.cells m) i n) =
      some (lTerm (term m) i n) := by
  have hh : (Allocation.span (Allocation.cells m) (i+1) n).mapM read =
      some (run (term m) (i+1) n) := mapM_run (read_ok hm) _ _
  simp only [readLookup,Allocation.lookupAt,read_ok hm,hh]
  rfl

theorem ls_ok (hm : Vk.Relative.Located m) (i : Nat) (ns : List Nat) :
    (Allocation.results (Allocation.cells m) i ns).mapM readLookup =
      some (lTerms (term m) i ns) := by
  induction ns generalizing i with
  | nil => rfl
  | cons n ns ih =>
    rw [Allocation.results,lTerms,List.mapM_cons,l_ok hm,ih]
    rfl

theorem ts_ok (hm : Vk.Relative.Located m) (s : Streams) :
    (tPart s (Allocation.cells m)).mapM (fun w => (read w).map Trash.Eval.mk) =
      some (tTerms (term m) (tStart s) s.trash) := by
  simp only [tTerms,run,List.map_map,Function.comp_def]
  apply map_ok
  intro a
  simp only [read_ok hm,Option.map_some]

#assert_axioms ts_ok [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
