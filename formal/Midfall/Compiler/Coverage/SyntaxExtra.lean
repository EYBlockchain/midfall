import Midfall.Compiler.Coverage.SyntaxEnding
import Midfall.Compiler.Backend.Constants
import Midfall.Compiler.DirectRender

/-! The optional Direct lines follow the fixed error words. The lexical
reader and the inliner see exactly their input list, in order. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Constants
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

variable {ctx : PartialCtx} {cs : Chars} {ts : Toks} {xs ys : Table} {hd : Header}

def extraLine (p : String × Nat) : String :=
  s!"uint256 internal constant {p.1} = {p.2};"

def lines (ctx : PartialCtx) : List String :=
  match ctx.quotientDirect with
  | some q => q.constants
  | none => []

def directTable (l : Direct.Layout) : Table :=
  [("Q_MAIN_ACC",l.state),("Q_R_MPTR",l.prime),("Y_POW_MPTR",l.power 0)] ++
    ((List.range l.count).map fun i => (s!"YP_{i}",l.power i)) ++
    ((List.range l.columns.length).map fun i => (s!"Q_BUCKET_{i}",l.selector + 32*i))

theorem direct_lines (l : Direct.Layout) :
    l.constants = (directTable l).map extraLine := by
  simp only [Direct.Layout.constants,directTable,List.map_append,List.map_map,
    List.map_cons,List.map_nil,Function.comp_def,extraLine]

theorem extra_text (ctx : PartialCtx) :
    (Text.tailText ctx).toList =
    (lines ctx).flatMap (fun s => '\n' :: ("    " ++ s).toList) := by
  rw [Text.extraChars_eq,Text.extraChars,lines]
  cases ctx.quotientDirect with
  | none => rfl
  | some q =>
    simp only
    conv => rhs; rw [← List.zipIdx_map_fst 0 q.constants]
    simp only [List.flatMap_map,String.toList_append,Text.literalChars]
    rfl

theorem section_key {p : String × Nat} (h : Constant p) : Section.Key p.1 := by
  obtain ⟨a,u,c,b⟩ := h
  refine ⟨name a,fun e => ?_,fun e => ?_,fun e => ?_⟩
  · exact a.2.2.1 (e.symm ▸ (show "BUILD_ID" ∈ forbidden by decide +kernel))
  · exact a.2.2.1 (e.symm ▸ (show "vk" ∈ forbidden by decide +kernel))
  · rw [e] at u
    contradiction

theorem extra_read {p : String × Nat} (h : Constant p) :
    Section ("    " ++ extraLine p).toList (declaration p) [p] := by
  have e : "    " ++ extraLine p = row p.1 0 0 (toString p.2) := by
    have hl : lead p.1 0 0 = "    uint256 internal constant " ++ (p.1 ++ " = ") := by
      simp only [lead,String.append_assoc]
      rfl
    simp only [extraLine,row,hl,toString,String.append_assoc,endWord,Bool.false_eq_true,ite_false]
    rfl
  rw [e]
  exact Section.row 0 0 (section_key h) (Printed.nat h.2.2.2)

theorem Late.extend (a : Late hd cs ts xs) (h : ∀ p ∈ ys, Constant p) :
    Late hd (cs ++ (ys.map extraLine).flatMap (fun s => '\n' :: ("    " ++ s).toList))
      (ts ++ ys.flatMap declaration) (xs ++ ys) := by
  induction ys generalizing cs ts xs with
  | nil => simpa using a
  | cons p ys ih =>
    have g := ih (a.right (extra_read (h p List.mem_cons_self)))
      (fun _ hp => h _ (List.mem_cons_of_mem _ hp))
    simpa only [Lex.join,List.map_cons,List.flatMap_cons,List.append_assoc,
      List.cons_append,List.nil_append] using g

theorem Late.direct (a : Late hd cs ts xs) (he : lines ctx = ys.map extraLine)
    (h : ∀ p ∈ ys, Constant p) :
    Late hd (cs ++ (Text.tailText ctx).toList)
      (ts ++ ys.flatMap declaration) (xs ++ ys) := by
  rw [extra_text,he]
  exact a.extend h

#assert_axioms direct_lines [propext] native []
#assert_axioms Late.direct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Constants
