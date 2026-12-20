import Midfall.Lowering.YulParse
import Midfall.Tools.Done

/-! Lexer for the generated Solidity subset. All branches are total and
unknown input is an error. Keep the two Yul compound symbols adjacent
in source even though the downstream parser expects two tokens. Strip
only line comments. The two strings are the only literals the templates
use. Numerals are canonicalized after checking the whole lexeme. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Source

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics YulSemantics.EVM

def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def hexWord (ds : List Char) : Option Nat := do
  guard (!ds.isEmpty && ds.length ≤ 64)
  ds.foldlM (fun n d => return n * 16 + (← hexDigit d)) 0

def readNumber (w : List Char) : Option Nat :=
  match w with
    | '0' :: 'x' :: ds => hexWord ds
    | '0' :: _ :: _ => none
    | [] => none
    | ds => do
       guard (ds.length ≤ 78 && ds.all Char.isDigit)
       (String.ofList ds).toNat?

def numeral (w : List Char) : Option Nat := do
  let n ← readNumber w
  if n < 2^256 then some n else none

theorem numeral_bound {w : List Char} {n : Nat} (h : numeral w = some n) :
    n < 2^256 := by
  obtain ⟨x, _, he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  · cases he; assumption
  · contradiction

def identChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'

def flush (word : List Char) (out : List String) : Option (List String) := do
  match word.reverse with
  | [] => some out
  | c :: cs =>
    if c.isDigit then return toString (← numeral (c :: cs)) :: out
    else return String.ofList (c :: cs) :: out

/-- No escaped strings, block comments, non-ASCII identifiers, or
arbitrary operators. Reject non-LF line terminators within a comment. -/
def scan : List Char → Bool → List Char → List String → Option (List String)
  | [], _, w, ts => (flush w ts).map List.reverse
  | c :: cs, true, w, ts =>
      if c == '\n' then scan cs false w ts
      else if c == '\t' || (32 ≤ c.toNat && c.toNat < 127) ||
          ['—', 'Σ', '·', '−'].contains c then scan cs true w ts
      else none
  | '/' :: '/' :: cs, false, w, ts => do
      let ts ← flush w ts
      scan cs true [] ts
  | ':' :: '=' :: cs, false, w, ts => do
      let ts ← flush w ts
      scan cs false [] ("=" :: ":" :: ts)
  | '-' :: '>' :: cs, false, w, ts => do
      let ts ← flush w ts
      scan cs false [] (">" :: "-" :: ts)
  | '&' :: '&' :: cs, false, w, ts => do
      let ts ← flush w ts
      scan cs false [] ("&&" :: ts)
  | '=' :: '=' :: cs, false, w, ts => do
      let ts ← flush w ts
      scan cs false [] ("==" :: ts)
  | '"' :: cs, false, w, ts => do
      let ts ← flush w ts
      if cs.take 12 == "memory-safe\"".toList then
        scan (cs.drop 12) false [] ("\"memory-safe\"" :: ts)
      else if cs.take 11 == "invalid vk\"".toList then
        scan (cs.drop 11) false [] ("\"invalid vk\"" :: ts)
      else none
  | c :: cs, false, w, ts => do
      if identChar c && c.toNat < 128 then scan cs false (c :: w) ts
      else
        let ts ← flush w ts
        if [' ', '\t', '\n'].contains c then scan cs false [] ts
        else if ['(', ')', '{', '}', ',', '.', '[', ']', ';', '='].contains c then
          scan cs false [] (String.singleton c :: ts)
        else none
termination_by cs _ _ _ => cs.length
decreasing_by all_goals simp <;> omega

def tokens (s : String) := scan s.toList false [] []
def lex (src : ByteArray) := (String.fromUTF8? src).bind tokens
def block (s : String) := (tokens s).bind YulParse.parseTokens

theorem lex_utf8 (s : String) : lex s.toUTF8 = tokens s := by
  unfold lex String.fromUTF8?
  rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
  rfl

example : tokens "{ // send\n let v := 0xff }" =
    some ["{", "let", "v", ":", "=", "255", "}"] := by decide +kernel
example : tokens "0x1g" = none := by decide +kernel
example : tokens "00" = none := by decide +kernel
example : tokens "x : = 0" = none := by decide +kernel
example : tokens "//\r}" = none := by decide +kernel

#assert_axioms numeral_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms lex_utf8 [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Source
