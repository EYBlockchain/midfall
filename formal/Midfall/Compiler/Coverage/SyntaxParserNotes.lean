import Midfall.Compiler.Coverage.SyntaxParserSplit
import Midfall.Compiler.Coverage.SyntaxComment

/-! Every dynamic lookup annotation is an ordinary comment, including the decimal row number and helper count. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
variable {n a k : Nat}

open WirePlan (Row)


open Lean Meta Elab Term in
/-- Extract the two template fragments. Reconstruction is kernel checked in `entries`. -/
elab "lookup_template%" : term => do
  let some e := (← getConstInfo ``lookups).value? | throwError "No lookup text"
  lambdaTelescope e fun _ x => do
    let x := x.consumeMData
    unless x.isAppOf ``ite do throwError "Missing conditional on the lookup count"
    let pos := x.appFn!.appArg!.consumeMData
    unless pos.isAppOf ``HAppend.hAppend do throwError "Missing lookup text prefix"
    let loop := pos.appArg!.consumeMData
    unless loop.isAppOf ``jinjaFor do throwError "Missing lookup traversal"
    mkAppM ``Prod.mk #[pos.appFn!.appArg!,loop.appArg!]

def entries : {p : String × (Row → JinjaLoop → String) // ∀ (c : PartialCtx) (a : Nat),
    lookups c a =
      if c.lookupHPlusAcc != 0 then p.1 ++ jinjaFor c.proofLayout.lookups p.2 else ""} := by
  exact ⟨lookup_template%,by intro c a; kernel_rfl⟩

def rowStart :=
  [ylet "lookup_helper_walk" (yvar "LOOKUP_HELPER_COMMS_MPTR_BASE"),
   ylet "lookup_z_walk" (yvar "LOOKUP_Z_COMMS_MPTR_BASE")]

theorem introduction : Span entries.val.1 (body rowStart) := by
  simp only [Span,entries,Text.literalChars]
  refine Shifted.of_piece (by kernel_rfl) ?_
  lexical_runs

def notes (i m : Nat) :=
  "\n            // lookup " ++ toString i ++ ": " ++ toString m ++
  " helper(s) + 1 acc\n            // Helper commitments for lookup " ++ toString i ++ ".\n"

def accNote (i : Nat) :=
  "\n            // Accumulator commitment for lookup " ++ toString i ++ ". This is\n"

theorem note_valid (i m : Nat) : Shifted (notes i m).toList [] := by
  let ws := "            ".toList
  have a : Comment (" lookup ".toList ++ ((toString i).toList ++ (": ".toList ++
      ((toString m).toList ++ " helper(s) + 1 acc".toList)))) :=
    .append (by decide +kernel) (.append (.decimal i)
      (.append (by decide +kernel) (.append (.decimal m) (by decide +kernel))))
  have b : Comment (" Helper commitments for lookup ".toList ++ ((toString i).toList ++ ".".toList)) :=
    .append (by decide +kernel) (.append (.decimal i) (by decide +kernel))
  have p := (show Piece ws [] from literal (by decide +kernel)).append a.line
  have q := (show Piece "            ".toList [] from literal (by decide +kernel)).append b.line
  have h := p.append q
  simp only [ws,List.append_assoc,List.append_nil] at h
  simp only [notes,String.toList_append,List.append_assoc]
  refine ⟨_,?_,h⟩
  kernel_rfl

theorem acc_valid (i : Nat) : Piece (accNote i).toList [] := by
  have a : Comment (" Accumulator commitment for lookup ".toList ++
      ((toString i).toList ++ ". This is".toList)) :=
    .append (by decide +kernel) (.append (.decimal i) (by decide +kernel))
  have p := (show Piece "\n            ".toList [] from literal (by decide +kernel)).append a.line
  simp only [List.append_assoc,List.append_nil] at p
  simp only [accNote,String.toList_append,List.append_assoc]
  exact p


#assert_axioms entries [propext, Classical.choice, Quot.sound] native []
#assert_axioms introduction [propext, Classical.choice, Quot.sound] native []
#assert_axioms note_valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms acc_valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
