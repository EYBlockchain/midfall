import Midfall.Compiler.Coverage.SyntaxComment
import Midfall.Compiler.Backend.KeySections

/-!
Line-by-line proof of the key's source grammar. The offsets in the Yul
are recovered as numbers from the bytes actually printed by the template.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Syntax.Key

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Source.Key (addr store stores close ast)
open Backend.Lex (Chars)
open YulSemantics.EVM

open Midfall.Generator (Line)

def Lines (xs : List Line) (ts : Toks) : Prop :=
  ∃ cs, xs.flatMap Text.lineTail ++ ['\n'] = '\n' :: cs ∧ Piece cs ts

variable {xs ys : List Line} {a b : Toks} {s : String}

theorem Lines.empty : Lines [] [] := ⟨[],rfl,.empty⟩

theorem Lines.append (h : Lines xs a) (g : Lines ys b) : Lines (xs ++ ys) (a ++ b) := by
  obtain ⟨cs,e,hc⟩ := h
  obtain ⟨ds,f,hd⟩ := g
  refine ⟨cs ++ ds,?_,hc.append hd⟩
  rw [List.flatMap_append,List.append_assoc,f,
    show '\n' :: ds = ['\n'] ++ ds by rfl,←List.append_assoc,e,List.cons_append]

theorem Lines.flatMap {α : Type} (xs : List α) {f : α → List Line} {g : α → Toks}
    (h : ∀ x ∈ xs, Lines (f x) (g x)) : Lines (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    exact (h x List.mem_cons_self).append (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem Lines.text (h : Piece (s.toList ++ ['\n']) a) : Lines [.text s] a :=
  ⟨_,by simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Text.lineTail,
    List.cons_append],h⟩

theorem comment (h : Comment s.toList) :
    Lines [.text (indentAt vkAssemblyLevel ++ "// " ++ s)] [] := by
  apply Lines.text
  simp only [String.toList_append,Text.indent_3,Text.literalChars,List.append_assoc]
  exact (Piece.replicate 12).append
    ((show Comment [' '] from by decide).append h).line

theorem comments {ls : List String} (h : ∀ x ∈ ls, Comment x.toList) :
    Lines (ls.map fun x => .text (indentAt vkAssemblyLevel ++ "// " ++ x)) [] := by
  induction ls with
  | nil => exact .empty
  | cons x ls ih =>
    exact (comment (h x List.mem_cons_self)).append
      (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem payload {i : Nat} (v : Word256) (hi : 32*i < 2^256) (h : Comment s.toList) :
    Lines [vkPayloadWordLine i v s] (statement (store (32*i) v)) := by
  have a : Piece "mstore(add(payload, ".toList ["mstore","(","add","(","payload",","] :=
    Syntax.literal (by decide +kernel)
  have m : Piece "), ".toList [")",","] := Syntax.literal (by decide +kernel)
  have z : Piece ") ".toList [")"] := Syntax.literal (by decide +kernel)
  have g := ((show Comment [' '] from by decide).append h).line
  have he {cs : Chars} : Delimiter (") ".toList ++ cs) := ⟨')',_,rfl,by decide⟩
  have he' {cs : Chars} : Delimiter ("), ".toList ++ cs) := ⟨')',_,rfl,by decide⟩
  have b := (padded v.isLt (pad := 64) (by decide) (by decide)).emit he (z.append g)
  have c := (padded hi (pad := 4) (by decide) (by decide)).emit he' (m.append b)
  have d := (Piece.replicate 12).append (a.append c)
  apply Lines.text
  simp only [String.toList_append,Text.indent_3,Text.literalChars,List.append_assoc]
  exact d

theorem finish {n : Nat} (h : n < 2^256) :
    Lines [.text (indentAt vkAssemblyLevel ++ "return(runtime, " ++ hexFilter n ++ ")")]
      (statement (close n)) := by
  have a : Piece "return(runtime, ".toList ["return","(","runtime",","] :=
    Syntax.literal (by decide +kernel)
  have z : Piece (")".toList ++ ['\n']) [")"] := Syntax.literal (by decide +kernel)
  have b := (hex h).emit (ds := ")".toList ++ ['\n']) (by decide +kernel) z
  apply Lines.text
  simp only [String.toList_append,Text.indent_3,List.append_assoc]
  exact (Piece.replicate 12).append (a.append b)

theorem append_body (a b : Body) : body (a ++ b) = body a ++ body b := by
  induction a with
  | nil => simp only [List.nil_append,body]
  | cons s a ih => rw [List.cons_append,body,body,ih,List.append_assoc]

#assert_axioms Lines.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms append_body [propext] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Key
