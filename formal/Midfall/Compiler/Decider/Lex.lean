import Midfall.Compiler.Scope.Check

/-! Lossless lexer for the single-address and pinned two-address verifier shells. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Generator Midfall.Lowering
open Midfall.Yul YulSemantics.EVM
open Source (Body Table Header Verifier Toks)
namespace Shell
open Parity (Token commentChar wordChar finishLine flush symbol quoted project)
open Scope.Grammar (license code HeaderOK TokenOK)

/-- Keep the token and annotation classifications used by the two-file
grammar. The second constructor has one additional quoted error literal.
Every character of a source file goes through this scanner. -/
def readTokens : List Char → Bool → List Char → List Token → Option (List Token)
  | [], true, w, ts => some (finishLine w ts).reverse
  | [], false, w, ts => (flush w ts).map List.reverse
  | c :: cs, true, w, ts =>
    if c == '\n' then readTokens cs false [] (finishLine w ts)
    else if commentChar c then readTokens cs true (c::w) ts
    else none
  | '/' :: '/' :: cs, false, w, ts => do
    let ts ← flush w ts
    readTokens cs true [] ts
  | ':' :: '=' :: cs, false, w, ts => do
    let ts ← flush w ts
    readTokens cs false [] (symbol ":=" :: ts)
  | '-' :: '>' :: cs, false, w, ts => do
    let ts ← flush w ts
    readTokens cs false [] (symbol "->" :: ts)
  | '&' :: '&' :: cs, false, w, ts => do
    let ts ← flush w ts
    readTokens cs false [] (symbol "&&" :: ts)
  | '=' :: '=' :: cs, false, w, ts => do
    let ts ← flush w ts
    readTokens cs false [] (symbol "==" :: ts)
  | '"' :: cs, false, w, ts => do
    let ts ← flush w ts
    if cs.take 12 == "memory-safe\"".toList then
      readTokens (cs.drop 12) false [] (quoted "\"memory-safe\"" :: ts)
    else if cs.take 11 == "invalid vk\"".toList then
      readTokens (cs.drop 11) false [] (quoted "\"invalid vk\"" :: ts)
    else if cs.take 17 == "invalid quotient\"".toList then
      readTokens (cs.drop 17) false [] (quoted "\"invalid quotient\"" :: ts)
    else none
  | c :: cs, false, w, ts => do
    if wordChar c w then readTokens cs false (c::w) ts
    else
      let ts ← flush w ts
      if [' ','\t','\n'].contains c then readTokens cs false [] ts
      else if ['(',')','{','}',',','.','[',']',';','='].contains c then
        readTokens cs false [] (symbol (String.singleton c) :: ts)
      else none
termination_by cs _ _ _ => cs.length
decreasing_by all_goals simp

def scan (src : Bytes) : Option (List Token) := do
  let text ← String.fromUTF8? src
  readTokens text.toList false [] []

def lexical (t : Token) : Prop :=
  TokenOK t ∨ t = quoted "\"invalid quotient\"" ∨
    (t.kind = .annotation ∧ t.spelling.startsWith "/// @param authorizedQuotient " = true ∧
      (t.spelling.splitOn "@").length = 2 ∧ t.spelling.contains "SPDX" = false)

instance (t : Token) : Decidable (lexical t) := by
  unfold lexical; infer_instance

def Stream (ts : List Token) : Prop :=
  (∀ t ∈ ts, lexical t) ∧ ts.head? = some ⟨license,.annotation⟩ ∧
  (ts.filter (fun t => t.spelling == license)).length = 1 ∧
  Parity.preamble ts = true ∧
  ((code ts).filter (fun t => t.kind == .version)).length = 1

instance (ts : List Token) : Decidable (Stream ts) := by unfold Stream; infer_instance

variable {src : Bytes} {ts : List Token} {t : Token} {n : Nat}

theorem original (h : scan src = some ts) :
    ∃ s : String, s.toUTF8 = src ∧ readTokens s.toList false [] [] = some ts := by
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨s,by
    unfold String.fromUTF8? at hs
    split at hs <;> cases hs
    rfl,h⟩

theorem numeric (h : Stream ts) (ht : t ∈ ts) (hn : t.kind = .decimal n ∨ t.kind = .hex n) :
    Source.numeral t.spelling.toList = some n ∧ n < 2^256 := by
  rcases h.1 t ht with he | rfl | ⟨he,_⟩
  · exact Scope.Grammar.numeric he hn
  · cases hn <;> contradiction
  · rw [he] at hn
    cases hn <;> contradiction

end Shell

#assert_axioms Shell.original [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.numeric [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
