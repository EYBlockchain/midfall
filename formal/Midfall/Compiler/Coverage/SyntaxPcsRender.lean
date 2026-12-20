import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxPcs
import Midfall.Compiler.Coverage.SyntaxComment

/-! Each printed PCS row appears once under the enclosing sub-block and its checked index comment. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Pcs
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Source (Body Table Verifier)
open Direct (num)
open YulSemantics.EVM
open Backend
variable {ctx : PartialCtx} {p : Shell.Pin} {m : Model}

open Backend.Lex (Chars)
open Source (Toks)
open Scope.Grammar (body braces)


open Envelope (light)
open GenAst


variable {xs : List String} {b : Body}

def subText (xs : List String) (i : Nat) :=
  "\n                // Generated PCS sub-block " ++ toString (i+1) ++
    ". These lines are\n                // emitted by the multi-prepare lowering pass and are kept\n                // grouped so gas checkpoints can attribute their cost.\n                {" ++
    jinjaFor xs (fun line _ => "\n                    " ++ line) ++ "\n                }"

def prefixLine : Chars := "\n                ".toList
def label (n : Nat) : Chars :=
  ['/', '/'] ++ ((" Generated PCS sub-block ".toList ++ (toString n).toList ++
    ". These lines are".toList) ++ ['\n'])

def rest : Chars := "                // emitted by the multi-prepare lowering pass and are kept\n                // grouped so gas checkpoints can attribute their cost.\n                {\n".toList

def close : Chars := "                }".toList

theorem label_ok (n : Nat) : Piece (label n) [] := by
  unfold label
  apply Comment.line
  exact ((show Comment " Generated PCS sub-block ".toList by decide +kernel).append
    (Comment.decimal n)).append (by decide +kernel)

def indented (xs : List String) :=
  (jinjaFor xs (fun line _ => "\n                    " ++ line)).toList

private theorem indent (xs : List String) :
    indented xs = xs.flatMap (fun s => '\n' :: (List.replicate 20 ' ' ++ s.toList)) := by
  rw [indented,Text.jinja_chars]
  simp only [String.toList_append,Text.literalChars]
  conv => rhs; rw [←List.zipIdx_map_fst 0 xs]
  simp only [List.flatMap_map]
  rfl

theorem shift (xs : List String) : indented xs ++ ['\n'] = '\n' :: rows xs := by
  rw [indent,rows]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.cons_append,List.append_assoc,row,ih,List.nil_append]

theorem sub_chars (xs : List String) (i : Nat) :
    (subText xs i).toList =
      prefixLine ++ label (i+1) ++ rest ++ rows xs ++ close := by
  unfold subText
  rw [String.toList_append,String.toList_append]
  change _ ++ indented xs ++ _ = _
  have he : "\n                }".toList = ['\n'] ++ close := by decide +kernel
  rw [he,List.append_assoc,List.append_assoc,← List.append_assoc (indented xs),shift]
  simp only [String.toList_append,prefixLine,label,rest,close,Text.literalChars,
    List.append_assoc,List.cons_append,List.nil_append]

theorem Printed.block (h : Printed xs b) (i : Nat) :
    Piece (subText xs i).toList (braces (body b)) := by
  rw [sub_chars]
  have p : Piece prefixLine [] := literal (by decide +kernel)
  have r : Piece rest ["{"] := literal (by decide +kernel)
  have e : Piece close ["}"] := literal (by decide +kernel)
  exact ((((p.append (label_ok _)).append r).append h).append e)

theorem blocks {xs : List (List String)} {bs : List Body} (h : List.Forall₂ Printed xs bs)
    (i : Nat) : Piece ((xs.zipIdx i).flatMap (fun p => (subText p.1 p.2).toList))
      (body (bs.map YulSemantics.Stmt.block)) := by
  induction h generalizing i with
  | nil => exact Piece.empty
  | cons h _ ih => exact (h.block i).append (ih (i+1))


def opening : {cs : Chars // ∀ {ctx : PartialCtx}, Envelope.Release ctx → ∀ xs : List (List String),
    light ++ (renderPcs ctx xs).toList =
    cs ++ (xs.zipIdx.flatMap (fun p => (subText p.1 p.2).toList)) ++ "\n            }".toList} :=
  ⟨_,by
    intro ctx h xs
    unfold renderPcs
    simp only [h.gas,h.trace,Bool.false_eq_true,Bool.false_and,ite_false,String.append_empty,
      String.toList_append,List.append_assoc]
    rewrite [Text.jinja_chars,←List.append_assoc]
    simp only [Text.literalChars]
    rfl⟩

theorem piece {xs : List (List String)} {bs : List Body} (s : Envelope.Release ctx)
    (h : List.Forall₂ Printed xs bs) :
    Piece (light ++ (renderPcs ctx xs).toList) (body [.block (bs.map YulSemantics.Stmt.block)]) := by
  rw [opening.property s]
  have a : Piece opening.val ["{"] := literal (by decide +kernel)
  have b : Piece "\n            }".toList ["}"] := literal (by decide +kernel)
  rw [body,Scope.Grammar.statement,body,List.append_nil]
  exact (a.append (blocks h 0)).append b

structure Gives (xs : List (List String)) (pv : PlanView) : Prop where
  planned : ∃ bs : List Body,
    GenAstPcs.computationsAst pv.meta_ pv.dat pv.memory pv.truncatedChallenges false = .ok bs ∧
      bs ≠ [] ∧ List.Forall₂ Printed xs bs

theorem emitted {xs : List (List String)} {pv : PlanView}
    (s : Envelope.Release ctx) (h : Gives xs pv) :
    Lex.Segment (light ++ (renderPcs ctx xs).toList) (body (emitPcsFromPlan pv)) := by
  obtain ⟨bs,hb,hn,hr⟩ := h.planned
  rw [emitPcsFromPlan,hb]
  cases bs with
  | nil => contradiction
  | cons _ _ => exact (piece s hr).segment

#assert_axioms sub_chars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms blocks [propext, Classical.choice, Quot.sound] native []
#assert_axioms opening [propext, Classical.choice, Quot.sound] native []
#assert_axioms piece [propext, Classical.choice, Quot.sound] native []
#assert_axioms emitted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Pcs
