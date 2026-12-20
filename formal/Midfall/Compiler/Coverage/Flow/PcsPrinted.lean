import Midfall.Compiler.Coverage.Flow.PcsPrintFinal
import Midfall.Compiler.Coverage.SyntaxPcsRender

/-! Every generated PCS sub-block lexes to the unmodified raw Yul AST. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsText

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {m : ConstraintSystemMeta} {d : Data} {w : VerifierMemoryLayout}
   {q cur : String} {tr : Bool} {x y : E} {es : List CommitmentEntry}
   {c : CommitmentEntry}

structure Ready (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (z : Generator.IntermediateSets) (bs : Pcs.Render.Grouping) : Prop where
  planned : Pcs.Planned m d z bs
  inputs : Inputs m d w
  source : w.pcsQEvalSourceTableMptr ≤ 2^240
  scratch : w.pcsPairingScratchMptr ≤ 2^240
  words : Accessible z
  points : ∀ es ∈ bs, Bases es

theorem joined {xs ys : List (List String)} {as bs : List Body}
    (hx : List.Forall₂ Printed xs as) (hy : List.Forall₂ Printed ys bs) :
    List.Forall₂ Printed (xs ++ ys) (as ++ bs) := by
  induction hx with
  | nil => exact hy
  | cons h _ ih => exact .cons h ih

theorem Ready.printed (h : Ready m d w z bs) (tr : Bool) :
    List.Forall₂ Printed (Pcs.Render.blocks m d w z bs tr) (PcsCode.blocks m d w z bs tr) := by
  have hs := h.planned.memory.2
  have hp : Pcs.Render.powerCount bs > 0 := Pcs.Render.power_positive h.planned
  rw [Pcs.Render.blocks,PcsCode.blocks,ite_eq_left hp]
  refine joined (joined ?_ (evaluations h.planned h.words h.source)) ?_
  · exact .cons (walk _ _ (hs.rot.trans (by decide)))
      (.cons (powers _ _ (hs.powers.trans (by decide))) .nil)
  · exact .cons (interpolation h.planned.indexed)
      (.cons (final h.planned h.inputs h.points tr) (.cons (pair w h.scratch) .nil))

theorem Ready.gives {pv : PlanView} (h : Ready pv.meta_ pv.dat pv.memory z bs) :
    Syntax.Pcs.Gives
      (Pcs.Render.blocks pv.meta_ pv.dat pv.memory z bs pv.truncatedChallenges) pv := by
  refine ⟨_,PcsCode.generated h.planned h.inputs.cols pv.memory pv.truncatedChallenges,
    ?_, h.printed _⟩
  simp [PcsCode.blocks]

#assert_axioms Ready.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ready.gives [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
