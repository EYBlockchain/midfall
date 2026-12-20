import Midfall.Compiler.Backend.Glyph

/-!
Post-pragma lexer for both surface checks. Numeric fields cannot absorb
a trailing dot here. The sole version lexeme belongs to the prologue.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex.Local

open Midfall Midfall.Generator


open Scope.Grammar
open Parity (Token)

def flush (w : Chars) (out : List Glyph) : Option (List Glyph) :=
  match w.reverse with
  | [] => some out
  | c :: cs =>
    if c.isDigit then (numeral (c::cs)).map (fun n => .number (c::cs) n :: out)
    else some (.identifier (c::cs) :: out)

def note (w : Chars) (out : List Glyph) :=
  if decide ('@' ∈ w.reverse) || contains w.reverse ['S','P','D','X'] then
    .annotation ("//" ++ trim w) :: out
  else out

def scan : Chars → Bool → Chars → List Glyph → Option (List Glyph)
  | [], true, w, ts => some (note w ts).reverse
  | [], false, w, ts => (flush w ts).map List.reverse
  | c :: cs, true, w, ts =>
    if c == '\n' then scan cs false [] (note w ts)
    else if Parity.commentChar c then scan cs true (c::w) ts
    else none
  | '/' :: '/' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs true [] ts
  | ':' :: '=' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs false [] (.symbol ":=" :: ts)
  | '-' :: '>' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs false [] (.symbol "->" :: ts)
  | '&' :: '&' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs false [] (.symbol "&&" :: ts)
  | '=' :: '=' :: cs, false, w, ts => do
    let ts ← flush w ts
    scan cs false [] (.symbol "==" :: ts)
  | '"' :: cs, false, w, ts => do
    let ts ← flush w ts
    if cs.take 12 == "memory-safe\"".toList then
      scan (cs.drop 12) false [] (.quoted "\"memory-safe\"" :: ts)
    else if cs.take 11 == "invalid vk\"".toList then
      scan (cs.drop 11) false [] (.quoted "\"invalid vk\"" :: ts)
    else none
  | c :: cs, false, w, ts =>
    if Source.identChar c && c.toNat < 128 then scan cs false (c::w) ts
    else if c == '.' && w.getLast?.any Char.isDigit then none
    else do
      let ts ← flush w ts
      if [' ','\t','\n'].contains c then scan cs false [] ts
      else if ['(',')','{','}',',','.','[',']',';','='].contains c then
        scan cs false [] (.symbol (String.singleton c) :: ts)
      else none
termination_by cs _ _ _ => cs.length
decreasing_by all_goals simp

private theorem no_version {cs : Chars} {n : Nat} (h : numeral cs = some n) :
    ¬ (String.ofList cs == Parity.version.spelling) = true := by
  intro he
  have eq : cs = ['0','.','8','.','3','0'] :=
    (String.toList_ofList).symm.trans (congrArg String.toList (eq_of_beq he))
  subst cs
  contradiction

theorem note_token (w : Chars) (out : List Glyph) :
    Parity.finishLine w (out.map Glyph.token) = (note w out).map Glyph.token := by
  rw [line_eq,line,note]
  split <;> rfl

theorem note_words (w : Chars) (out : List Glyph) : rev (note w out) = rev out := by
  rw [note]
  split
  · rw [rev_cons]; rfl
  · rfl

theorem flush_token {w : Chars} {out ts : List Glyph} (h : flush w out = some ts) :
    Parity.flush w (out.map Glyph.token) = some (ts.map Glyph.token) ∧
    Source.flush w (rev out) = some (rev ts) := by
  unfold flush at h
  unfold Parity.flush Source.flush
  cases hw : w.reverse with
  | nil => rw [hw] at h; cases h; exact ⟨rfl,rfl⟩
  | cons c cs =>
    rw [hw] at h
    by_cases hc : c.isDigit = true
    · simp only [hc,ite_true] at h ⊢
      obtain ⟨n,hn,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [rev_cons]
      simp only [Parity.numeric,no_version hn,numeral_eq,hn,Option.bind_eq_bind,
        Option.bind_some]
      exact ⟨rfl,rfl⟩
    · simp only [ite_eq_right hc] at h ⊢
      cases h
      rw [rev_cons]
      exact ⟨rfl,rfl⟩

end Midfall.CheckedGenerator.Backend.Lex.Local
