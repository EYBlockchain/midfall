import Midfall.Compiler.Coverage.Flow.PcsCodePass

/-! The AST and renderer advance their cursors by the same cumulative MSM cost. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsCode

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {m : ConstraintSystemMeta} {d : Data} {w : VerifierMemoryLayout}
  {phase : Pass} {tr : Bool} {q cur : String} {acc : Cursor}
  {es : List CommitmentEntry} {c : CommitmentEntry}

theorem counted {α : Type} {f : Cursor → α → Cursor}
    (hs : ∀ a x, (f a x).1 = a.1 + 1) (xs : List α) (a : Cursor) :
    (xs.foldl f a).1 = a.1 + xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,hs,List.length_cons]
    omega

theorem expansion_cursor (m : ConstraintSystemMeta) (d : Data) (phase : Pass) (k : Nat)
    (q cur : String) :
    (expansion m d phase k q cur).1 = k + linearizationTermCount m := by
  unfold expansion
  dsimp only
  rw [counted (f := selected d phase _) (fun _ _ => rfl),
      counted (f := limb m phase _) (by intro a i; unfold limb; dsimp only; split <;> rfl)]
  simp [linearizationTermCount,enumIdx,Nat.add_assoc]

theorem step_cursor (m : ConstraintSystemMeta) (d : Data) (phase : Pass) (j : Nat)
    (st : Cursor) (c : Nat × CommitmentEntry) :
    (step m d phase j st c).1 = st.1 + Pcs.Render.cost m d c.2 := by
  unfold step Pcs.Render.cost
  split
  · rfl
  dsimp only
  split
  · exact expansion_cursor _ _ _ _ _ _
  · rfl

theorem folded_cursor {α : Type} {f : Cursor → α → Cursor}
    {g : Pcs.Render.Cursor → α → Pcs.Render.Cursor}
    (hs : ∀ a b, a.1 = b.1 → ∀ x, (f a x).1 = (g b x).1)
    (xs : List α) (a : Cursor) (b : Pcs.Render.Cursor) (he : a.1 = b.1) :
    (xs.foldl f a).1 = (xs.foldl g b).1 := by
  induction xs generalizing a b with
  | nil => exact he
  | cons x xs ih => exact ih _ _ (hs _ _ he x)

theorem group_count (m : ConstraintSystemMeta) (d : Data) (phase : Pass)
    (st : Cursor) (b : Pcs.Render.Cursor) (he : st.1 = b.1)
    (row : Nat × List CommitmentEntry) :
    (group m d phase st row).1 = (Pcs.Render.group m d phase.text b row).1 := by
  apply folded_cursor _ _ _ _ he
  intro a b hab c
  rw [step_cursor,Pcs.Render.step_cursor,hab]

theorem trace_count (m : ConstraintSystemMeta) (d : Data) (phase : Pass)
    (j : Nat) (cs : List CommitmentEntry) :
    (group m d phase (0,[]) (j,cs)).1 = qComTermsForSet m d cs :=
  (group_count m d phase (0,[]) (0,[]) rfl (j,cs)).trans (Pcs.Render.group_cursor ..)

theorem count (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Pcs.Render.Grouping) :
    (materialize m d w bs).1 = (Pcs.Render.materialize m d w bs).1 :=
  folded_cursor (group_count m d (finalPass w)) _ _ _ rfl

theorem total (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Pcs.Render.Grouping) :
    (materialize m d w bs).1 + 1 = (finalMsmShape m d bs).terms := by
  rw [count,Pcs.Render.materialize_cursor]

#assert_axioms trace_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms total [propext, Classical.choice, Quot.sound] native []

end PcsCode

end Midfall.CheckedGenerator.Coverage.Flow
