import Midfall.Compiler.Parity.Tokens

/-!
A maximal-munch scanner over strictly decoded original UTF-8 bytes.
This is the same restricted alphabet as Source.scan, with LF line
comments, space/tab/LF layout and the two fixed quoted strings.
Other strings, block comments, lone compound characters, carriage
returns and unsupported Unicode are outside the pinned grammar.

Words end before a comment is consumed. A newline cannot fuse a
pair of operators or split a raw token. The pinned 0.8.30 version
is one lexeme. Whitespace inside it is rejected.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parity

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Header Verifier)


def commentChar (c : Char) : Bool :=
  c == '\t' || (32 ≤ c.toNat && c.toNat < 127) || ['—','Σ','·','−'].contains c

def wordChar (c : Char) (w : List Char) : Bool :=
  (Source.identChar c && c.toNat < 128) || (c == '.' && w.getLast?.any Char.isDigit)

def scan : List Char → Bool → List Char → List Token → Option (List Token)
  | [], true, w, ts => some (finishLine w ts).reverse
  | [], false, w, ts => (flush w ts).map List.reverse
  | c :: cs, true, w, ts =>
    if c == '\n' then scan cs false [] (finishLine w ts)
    else if commentChar c then scan cs true (c::w) ts
    else none
  | '/' :: '/' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs true [] ts
  | ':' :: '=' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs false [] (symbol ":=" :: ts)
  | '-' :: '>' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs false [] (symbol "->" :: ts)
  | '&' :: '&' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs false [] (symbol "&&" :: ts)
  | '=' :: '=' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs false [] (symbol "==" :: ts)
  | '"' :: cs, false, w, ts => do
    let ts ← flush w ts
    if cs.take 12 == "memory-safe\"".toList then
      scan (cs.drop 12) false [] (quoted "\"memory-safe\"" :: ts)
    else if cs.take 11 == "invalid vk\"".toList then
      scan (cs.drop 11) false [] (quoted "\"invalid vk\"" :: ts)
    else none
  | c :: cs, false, w, ts => do
    if wordChar c w then scan cs false (c::w) ts
    else
      let ts ← flush w ts
      if [' ','\t','\n'].contains c then scan cs false [] ts
      else if ['(',')','{','}',',','.','[',']',';','='].contains c then
        scan cs false [] (symbol (String.singleton c) :: ts)
      else none
termination_by cs _ _ _ => cs.length
decreasing_by all_goals simp <;> omega

def tokens (text : String) := scan text.toList false [] []

def preamble (ts : List Token) : Bool :=
  ((ts.filter (fun t => t.kind != .annotation)).take 4 ==
    [name "pragma",name "solidity",version,symbol ";"])

/-- Check the scanner projection against the parser's own lexer on
the same input. No transformed file is passed to the parser. -/
def lex (src : ByteArray) : Option (List Token) := do
  let text ← String.fromUTF8? src
  let ts ← tokens text
  guard (preamble ts)
  let normalized ← Source.tokens text
  guard (project ts == normalized)
  return ts

/-- Independent membership conditions used in SameFiles. -/
structure Scanned (src : ByteArray) (ts : List Token) : Prop where
  original : ∃ text, String.fromUTF8? src = some text ∧ tokens text = some ts
  pragma : preamble ts = true
  normalized : Source.lex src = some (project ts)

theorem lex_iff {src : ByteArray} {ts : List Token} :
    lex src = some ts ↔ Scanned src ts := by
  constructor
  · intro h
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,hn,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp [guard] at hp hn
    refine ⟨⟨s,hs,hx⟩,hp,?_⟩
    rw [Source.lex,hs,Option.bind_some,hy,hn]
  · rintro ⟨⟨s,hs,hx⟩,hp,hn⟩
    rw [Source.lex,hs,Option.bind_some] at hn
    simp [lex,hs,hx,hp,hn,guard]

theorem Scanned.utf8 {src : ByteArray} {ts : List Token} (h : Scanned src ts) :
    ∃ s, s.toUTF8 = src ∧ tokens s = some ts := by
  obtain ⟨s,hs,hx⟩ := h.original
  refine ⟨s,?_,hx⟩
  unfold String.fromUTF8? at hs
  split at hs
  · cases hs
    rfl
  · cases hs

#assert_axioms lex_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Scanned.utf8 [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parity
