import Midfall.Compiler.Coverage.Vm.OptPieces

/-! The compact candidate collector only gathers covered matrices. Its preparation pass preserves the contiguous-view invariant. -/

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

theorem collected (ho : options opts) (hz : genuine b z)
    (h : m ∈ collect b opts n z) : MatrixOk b m := by
  induction n generalizing z with
  | zero => simp [collect] at h
  | succ n ih =>
    cases z with
    | sum x y =>
      rw [collect] at h
      obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp h
      have hh := (pieces_ok ho hz).1 p hp
      cases p with
      | scalar z => exact ih hh h
      | matrix M =>
        obtain rfl := List.mem_singleton.mp h
        exact hh
    | product x y =>
      rw [collect,List.mem_append] at h
      rcases h with h|h
      · exact ih (genuine.product.mp hz).1 h
      · exact ih (genuine.product.mp hz).2 h
    | negated z => exact ih (z := z) hz h
    | constant | slot | simpleSelector => simp [collect] at h

theorem candidates_ok (ho : options opts) (h : m ∈ candidates b opts) : MatrixOk b m := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp h
  exact collected ho (fun _ hl => ⟨g,hg,hl⟩) h

theorem Tidy.prepare (h : Tidy b s) (h0 : b.layout.stackWords = 0)
    {vs : List Nat} {xs : List (List Formula)}
    (hr : (xs.mapM (Emit.directView b)).run s = some (vs,t)) : Tidy b t := by
  induction xs generalizing s vs with
  | nil =>
    rw [List.mapM_nil] at hr
    obtain ⟨rfl,rfl⟩ := pureRun hr
    exact h
  | cons z zs ih =>
    rw [List.mapM_cons] at hr
    obtain ⟨p,mid,h₁,hr⟩ := bindRun hr
    obtain ⟨_,last,h₂,hr⟩ := bindRun hr
    obtain ⟨rfl,rfl⟩ := pureRun hr
    exact ih (h.directView h0 h₁).1 h₂

#assert_axioms collected [propext, Classical.choice, Quot.sound] native []
#assert_axioms candidates_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.prepare [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
