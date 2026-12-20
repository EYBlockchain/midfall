import Midfall.Compiler.Coverage.SyntaxChunks

/-! The transcript never declares a function, even across a dynamic number of advice and lookup phases. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d n : Nat}


open GenAst

theorem flatten_sig {α : Type} (xs : List α) (f : α → Body)
    (h : ∀ x, prototypes (f x) = []) : prototypes (xs.map f).flatten = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatten_cons,prototypes_append,h,ih,List.nil_append]

theorem map_sig {α : Type} (xs : List α) (f : α → S)
    (h : ∀ x, prototypes [f x] = []) : prototypes (xs.map f) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,← List.singleton_append,prototypes_append,h,ih,List.nil_append]

theorem if_sig {q : Prop} [Decidable q] (h : prototypes b = []) :
    prototypes (if q then b else []) = [] := by
  split
  · exact h
  · rfl

theorem transcript_sig (pv : PlanView) : prototypes (emitTranscriptParser pv) = [] := by
  simp only [emitTranscriptParser,emitTranscriptParserAt,prototypes_append]
  repeat' first | apply List.append_eq_nil_iff.mpr; constructor
                | apply flatten_sig; intro y
                | apply map_sig; intro y
                | apply if_sig
                | rw [prototypes_append]
                | rfl

#assert_axioms transcript_sig [propext] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
