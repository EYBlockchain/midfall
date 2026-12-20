import Midfall.Compiler.Backend.Split
import Midfall.LoweringV2.Program

/-!
Read the actual rendered constant table using character lists. The
result preserves each identifier and literal value in order, including
duplicates and the reference parser's two filtered shell names.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Lowering Midfall.LoweringV2 Midfall.Generator


abbrev Chars := List Char

def trim (xs : Chars) : Chars :=
  ((xs.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

theorem starts (s t : String) :
    s.startsWith t = t.toList.isPrefixOf s.toList := by
  rw [Bool.eq_iff_iff, String.startsWith_string_iff, List.isPrefixOf_iff_prefix]

theorem trim_ofList (xs : Chars) :
    Inline.myTrim (.ofList xs) = String.ofList (trim xs) := by
  rw [Inline.myTrim,String.toList_ofList]
  rfl

theorem drop_ofList (xs : Chars) (n : Nat) :
    Inline.strDrop (.ofList xs) n = String.ofList (xs.drop n) := by
  rw [Inline.strDrop,String.toList_ofList]

def literal (xs : Chars) : Nat :=
  if ['0','x'].isPrefixOf xs then
    (xs.drop 2).foldl (fun n c => n * 16 + Inline.hexDigitVal c) 0
  else xs.foldl (fun n c => if c.isDigit then n * 10 + (c.toNat - '0'.toNat) else n) 0

theorem literal_eq (xs : Chars) :
    Inline.natOfLiteral (.ofList xs) = literal xs := by
  simp only [Inline.natOfLiteral,starts,drop_ofList,String.toList_ofList,literal]
  rw [show "0x".toList = ['0','x'] from String.toList_ofList]

def introText : Chars := "uint256 internal constant ".toList

def row (s : Chars) : Option (Chars × Nat) :=
  let t := trim s
  if introText.isPrefixOf t then
    match splitChars (t.drop introText.length) ['='] with
    | [nm, v] => match splitChars v [';'] with
        | [val, _] => some (trim nm, literal (trim val))
        | _ => none
    | _ => none
  else none

def quoted (p : Chars × Nat) := (String.ofList p.1, p.2)

private theorem readValue (name val : Chars) :
    (match (String.ofList val).splitOn ";" with
    | [v, _] => some (Inline.myTrim (.ofList name), Inline.natOfLiteral (Inline.myTrim v))
    | _ => none) =
    (match splitChars val [';'] with
     | [v,_] => some (trim name, literal (trim v))
     | _ => none).map quoted := by
  rw [show ";" = String.ofList [';'] from rfl,split_ofList]
  generalize splitChars val [';'] = terms
  match terms with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [v,w] =>
    simp only [List.map_cons,List.map_nil,trim_ofList,literal_eq,Option.map_some,quoted]

theorem row_eq (s : Chars) :
    Inline.solConstantLine? (String.ofList s) = (row s).map quoted := by
  unfold Inline.solConstantLine? row
  simp only [trim_ofList,starts,String.toList_ofList,drop_ofList]
  unfold introText
  rw [String.length_toList]
  split
  · rw [show "=" = String.ofList ['='] from rfl,split_ofList]
    generalize splitChars _ _ = terms
    match terms with
    | [] | [_] | _ :: _ :: _ :: _ => rfl
    | [n,v] => exact readValue n v
  · rfl

def keep (p : Chars × Nat) : Bool :=
  p.1 != ['v','k'] && p.1 != ['s','u','c','c','e','s','s']

def rows (ls : List Chars) : List (Chars × Nat) :=
  (ls.filterMap row).filter keep

def table (cs : Chars) := rows (splitChars cs ['\n'])

theorem keep_eq (p : Chars × Nat) :
    ((quoted p).1 != "vk" && (quoted p).1 != "success") = keep p := by
  rw [show "vk" = String.ofList ['v','k'] from rfl,
    show "success" = String.ofList ['s','u','c','c','e','s','s'] from rfl]
  rw [Bool.eq_iff_iff]
  simp only [quoted,keep,Bool.and_eq_true,bne_iff_ne,ne_eq,String.ofList_inj]

theorem rows_eq (ls : List Chars) :
    (((ls.map String.ofList).filterMap Inline.solConstantLine?).filter
      fun c => c.1 != "vk" && c.1 != "success") = (rows ls).map quoted := by
  simp only [rows,List.filterMap_map,Function.comp_def,row_eq]
  rw [← List.map_filterMap,List.filter_map]
  simp only [Function.comp_def,keep_eq]

theorem table_eq (m : Model) :
    constTableOf m = (table (renderConstants (partialCtxOfVerifier m)).toList).map quoted := by
  unfold constTableOf
  rw [split,show "\n".toList = ['\n'] from String.toList_ofList]
  exact rows_eq _

#assert_axioms row_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms table_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
