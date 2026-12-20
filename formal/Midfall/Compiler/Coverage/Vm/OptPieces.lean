import Midfall.Compiler.Coverage.Vm.OptMatrix
import Mathlib.Data.List.SplitBy

/-! Splitting sums into scalar fragments and coefficient matrices preserves the polynomial and cannot increase the node budget. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

open Qvm (nodes)

open CompactDirect (ordered)
variable {L R : Limb} {P : PairTerm} {ps : List PairTerm}
  {ls rs : List Limb} {m : Convolution}

open CompactDirect (Piece pieces collect candidates Pattern Catalog Action actions)
variable {us vs ws : List Piece} {cat : Catalog} {pat : Pattern}

def clear (b : Build) : Piece → Prop
  | .scalar z => genuine b z
  | .matrix m => MatrixOk b m

def cost : Piece → Nat
  | .scalar z => nodes z + 1
  | .matrix _ => 2

noncomputable def pieceValue (b : Build) : Piece → Coeff
  | .scalar z => value b z
  | .matrix m => matrixValue b m

def footprint (us : List Piece) := (us.map cost).sum

noncomputable def component (b : Build) (us : List Piece) := (us.map (pieceValue b)).sum

def Clear (b : Build) (us : List Piece) := ∀ t ∈ us, clear b t

@[simp] theorem footprint_nil : footprint [] = 0 := rfl
@[simp] theorem footprint_cons {u : Piece} :
    footprint (u :: us) = cost u + footprint us := by simp [footprint]
@[simp] theorem footprint_append :
    footprint (us ++ vs) = footprint us + footprint vs := by simp [footprint]
@[simp] theorem component_nil : component b [] = 0 := rfl
@[simp] theorem component_cons {u : Piece} :
    component b (u :: us) = pieceValue b u + component b us := by simp [component]
@[simp] theorem component_append :
    component b (us ++ vs) = component b us + component b vs := by simp [component]
@[simp] theorem clear_nil : Clear b [] := by simp [Clear]
@[simp] theorem clear_cons {u : Piece} :
    Clear b (u :: us) ↔ clear b u ∧ Clear b us := by simp [Clear]
@[simp] theorem clear_append :
    Clear b (us ++ vs) ↔ Clear b us ∧ Clear b vs := by simp only [Clear,List.forall_mem_append]

structure Segment (b : Build) (us : List Piece) (xs : List Formula) : Prop where
  clean : Clear b us
  size : footprint us ≤ mass xs
  eval : component b us = total b xs

def analyze (b : Build) (opts : Options) (xs : List Formula) : List Piece :=
  match CompactDirect.recognize b opts xs with
  | some d => [.matrix d]
  | none => xs.map Piece.scalar

theorem analyze_ok (ho : options opts) (hz : Original b xs) :
    Segment b (analyze b opts xs) xs := by
  rw [analyze]
  split
  · rename_i m hm
    obtain ⟨hc,he,hp⟩ := recognized ho hz hm
    exact ⟨clear_cons.mpr ⟨hc,clear_nil⟩,by simpa [cost] using mass_pos hp,
      by simpa [pieceValue] using he⟩
  · rename_i hnone
    clear hnone
    induction xs with
    | nil => exact ⟨clear_nil,le_rfl,rfl⟩
    | cons z xs ih =>
      obtain ⟨hg,hs⟩ := original_cons.mp hz
      have hh := ih hs
      rw [List.map_cons]
      refine ⟨clear_cons.mpr ⟨hg,hh.clean⟩,?_,?_⟩
      · rw [footprint_cons,mass_cons,cost]
        exact Nat.add_le_add_left hh.size _
      · rw [component_cons,hh.eval]
        rfl

theorem segments (ho : options opts) {xs : List (List Formula)}
    (hz : Original b xs.flatten) :
    Segment b (xs.flatMap (analyze b opts)) xs.flatten := by
  induction xs with
  | nil => exact ⟨clear_nil,le_rfl,rfl⟩
  | cons xs ys ih =>
    rw [List.flatten_cons] at hz
    obtain ⟨hx,hy⟩ := original_append.mp hz
    obtain ⟨hg,hm,he⟩ := analyze_ok ho hx
    obtain ⟨hp,hn,hv⟩ := ih hy
    rw [List.flatMap_cons,List.flatten_cons]
    exact ⟨clear_append.mpr ⟨hg,hp⟩,by rw [footprint_append,mass_append]; omega,
      by rw [component_append,total_append,he,hv]⟩

theorem pieces_ok (ho : options opts) (hz : genuine b z) :
    Clear b (pieces b opts z) ∧ footprint (pieces b opts z) ≤ nodes z + 1 ∧
      component b (pieces b opts z) = value b z := by
  obtain ⟨hg,hm,he⟩ := sums_ok hz
  let groups := (sumTerms z).splitBy fun x y => (pairTerm x).isSome == (pairTerm y).isSome
  have hh : groups.flatten = sumTerms z := List.flatten_splitBy _ _
  rw [← hh] at hg hm he
  have hs := segments ho hg
  exact ⟨hs.clean,hs.size.trans hm,hs.eval.trans he⟩

#assert_axioms footprint_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms footprint_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms footprint_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms component_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms component_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms component_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms analyze_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms segments [propext, Classical.choice, Quot.sound] native []
#assert_axioms pieces_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
