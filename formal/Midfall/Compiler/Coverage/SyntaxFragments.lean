import Midfall.Compiler.Coverage.SyntaxNumbers
import Midfall.Compiler.Backend.Simulate

/-!
Compositional lexer for fragments of generated code. A fragment can be
followed by arbitrary characters. Its last character must close a token,
and it cannot be half of a compound operator or an unfinished comment.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open YulSemantics.EVM


open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)


structure Emits (cs : Chars) (gs : List Glyph) : Prop where
  step : ∀ rest acc, scan (cs ++ rest) false [] acc =
    scan rest false [] (gs.reverse ++ acc)
  legal : ∀ g ∈ gs, g.ok = true

def Piece (cs : Chars) (ts : Toks) : Prop := ∃ gs, Emits cs gs ∧ words gs = ts

variable {cs ds : Chars} {ts us : Toks} {gs hs : List Glyph}

theorem Emits.append (a : Emits cs gs) (b : Emits ds hs) :
    Emits (cs ++ ds) (gs ++ hs) := by
  refine ⟨?_,fun g h => (List.mem_append.mp h).elim (a.legal g) (b.legal g)⟩
  intro t acc
  rw [List.append_assoc,a.step,b.step,List.reverse_append,List.append_assoc]

theorem Emits.complete (a : Emits cs gs) : scan cs false [] [] = some gs := by
  have h := a.step [] []
  simp only [List.append_nil,scan.eq_2] at h
  exact h.trans (show some gs.reverse.reverse = some gs by rw [List.reverse_reverse])

theorem Piece.empty : Piece [] [] := ⟨[],⟨fun _ _ => rfl,by simp⟩,rfl⟩

theorem Piece.append (a : Piece cs ts) (b : Piece ds us) :
    Piece (cs ++ ds) (ts ++ us) := by
  obtain ⟨_,h,rfl⟩ := a
  obtain ⟨_,k,rfl⟩ := b
  exact ⟨_,h.append k,List.flatMap_append⟩

theorem Piece.segment (a : Piece cs ts) : Lex.Segment cs ts := by
  obtain ⟨_,h,rfl⟩ := a
  apply Lex.Local.verified_ok
  rw [Lex.Local.verified,h.complete]
  simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  exact ⟨h.legal,trivial⟩

theorem Piece.flatMap {α : Type} (xs : List α) {f : α → Chars} {g : α → Toks}
    (h : ∀ x ∈ xs, Piece (f x) (g x)) : Piece (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih =>
    exact (h x List.mem_cons_self).append (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

private theorem flush_more {w : Chars} {out gs : List Glyph}
    (h : flush w out = some gs) (acc : List Glyph) :
    flush w (out ++ acc) = some (gs ++ acc) := by
  unfold flush at h ⊢
  cases hw : w.reverse with
  | nil => rw [hw] at h; cases h; rfl
  | cons c cs =>
    rw [hw] at h
    by_cases hi : c.isDigit = true
    · simp only [hi,ite_true] at h ⊢
      obtain ⟨_,he,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [he]; rfl
    · simp only [ite_eq_right hi] at h ⊢
      cases h; rfl

private theorem note_more (w : Chars) (out acc : List Glyph) :
    note w (out ++ acc) = note w out ++ acc := by
  unfold note
  split <;> rfl

/-- Static scanner ending at a fragment boundary. Reject trailing
look-ahead characters. Quoted literals belong to the fixed shell. -/
private def through : Chars → Bool → Chars → List Glyph → Option (List Glyph)
  | [], b, w, out => if b || !w.isEmpty then none else some out
  | c :: cs, true, w, ts =>
    if c == '\n' then through cs false [] (note w ts)
    else if Parity.commentChar c then through cs true (c::w) ts else none
  | '/' :: '/' :: cs, false, w, ts => do
    let ts ← flush w ts
    through cs true [] ts
  | ':' :: '=' :: cs, false, w, ts => do
    let ts ← flush w ts
    through cs false [] (.symbol ":=" :: ts)
  | '-' :: '>' :: cs, false, w, ts => do
    let ts ← flush w ts
    through cs false [] (.symbol "->" :: ts)
  | '&' :: '&' :: cs, false, w, ts => do
    let ts ← flush w ts
    through cs false [] (.symbol "&&" :: ts)
  | '=' :: '=' :: cs, false, w, ts => do
    let ts ← flush w ts
    through cs false [] (.symbol "==" :: ts)
  | c :: cs, false, w, ts =>
    if ['/',':','-','&','"'].contains c || (c == '=' && cs.isEmpty) then none
    else if Source.identChar c && c.toNat < 128 then through cs false (c::w) ts
    else if c == '.' && w.getLast?.any Char.isDigit then none
    else do
      let ts ← flush w ts
      if [' ','\t','\n'].contains c then through cs false [] ts
      else if ['(',')','{','}',',','.','[',']',';','='].contains c then
        through cs false [] (.symbol (String.singleton c) :: ts)
      else none

private theorem through_char {c : Char} {xs : Chars}
    (h : ¬ (['/',':','-','&','"'].contains c || (c == '=' && xs.isEmpty)) = true)
    (h5 : ∀ s, c = '=' → xs = '=' :: s → False)
    (rest w : Chars) (ts : List Glyph) :
    scan (c :: (xs ++ rest)) false w ts =
    (if Source.identChar c && c.toNat < 128 then scan (xs ++ rest) false (c::w) ts
    else if c == '.' && w.getLast?.any Char.isDigit then none
    else do
      let ts ← flush w ts
      if [' ','\t','\n'].contains c then scan (xs ++ rest) false [] ts
      else if ['(',')','{','}',',','.','[',']',';','='].contains c then
        scan (xs ++ rest) false [] (.symbol (String.singleton c) :: ts)
      else none) := by
  apply scan.eq_10
  · rintro _ rfl; exact (h rfl).elim
  · rintro _ rfl; exact (h rfl).elim
  · rintro _ rfl; exact (h rfl).elim
  · rintro _ rfl; exact (h rfl).elim
  · rintro _ rfl he
    cases xs with
    | nil => exact h rfl
    | cons x xs => exact h5 xs rfl (by rw [(List.cons.inj he).1])
  · rintro rfl; exact h rfl

set_option maxHeartbeats 520000 in
private theorem through_sound {b : Bool} {w : Chars} {out : List Glyph}
    (h : through cs b w out = some gs) (rest : Chars) (acc : List Glyph) :
    scan (cs ++ rest) b w (out ++ acc) = scan rest false [] (gs ++ acc) := by
  induction cs,b,w,out using through.induct with
  | case1 b w out he =>
    rw [through.eq_1,ite_eq_left he] at h; contradiction
  | case2 b w out he =>
    rw [through.eq_1,ite_eq_right he] at h
    cases h; cases b <;> cases w <;> first | rfl | exact (he rfl).elim
  | case3 c cs w ts hc ih =>
    rw [through.eq_2,ite_eq_left hc] at h
    rw [List.cons_append,scan.eq_3,ite_eq_left hc,note_more]
    exact ih h
  | case4 c cs w ts hc hd ih =>
    rw [through.eq_2,ite_eq_right hc,ite_eq_left hd] at h
    rw [List.cons_append,scan.eq_3,ite_eq_right hc,ite_eq_left hd]
    exact ih h
  | case5 c cs w ts hc hd =>
    rw [through.eq_2,ite_eq_right hc,ite_eq_right hd] at h
    contradiction
  | case6 cs w ts ih =>
    rw [through.eq_3] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append,List.cons_append,scan.eq_4,flush_more hf]
    exact ih os hg
  | case7 cs w ts ih =>
    rw [through.eq_4] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append,List.cons_append,scan.eq_5,flush_more hf]
    exact ih os hg
  | case8 cs w ts ih =>
    rw [through.eq_5] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append,List.cons_append,scan.eq_6,flush_more hf]
    exact ih os hg
  | case9 cs w ts ih =>
    rw [through.eq_6] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append,List.cons_append,scan.eq_7,flush_more hf]
    exact ih os hg
  | case10 cs w ts ih =>
    rw [through.eq_7] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append,List.cons_append,scan.eq_8,flush_more hf]
    exact ih os hg
  | case11 c cs w ts h1 h2 h3 h4 h5 he =>
    rw [through.eq_8 _ _ _ _ h1 h2 h3 h4 h5,ite_eq_left he] at h
    contradiction
  | case12 c cs w ts h1 h2 h3 h4 h5 he hi ih =>
    rw [through.eq_8 _ _ _ _ h1 h2 h3 h4 h5,ite_eq_right he,ite_eq_left hi] at h
    rw [List.cons_append,through_char he h5,ite_eq_left hi]
    exact ih h
  | case13 c cs w ts h1 h2 h3 h4 h5 he hi hd =>
    rw [through.eq_8 _ _ _ _ h1 h2 h3 h4 h5,ite_eq_right he,ite_eq_right hi,
      ite_eq_left hd] at h
    contradiction
  | case14 c cs w ts h1 h2 h3 h4 h5 he hi hd iw isym =>
    rw [through.eq_8 _ _ _ _ h1 h2 h3 h4 h5,ite_eq_right he,ite_eq_right hi,
      ite_eq_right hd] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append,through_char he h5,ite_eq_right hi,ite_eq_right hd,flush_more hf]
    simp only [Option.bind_eq_bind,Option.bind_some]
    split at hg
    · rename_i e
      rw [ite_eq_left e]
      exact iw os hg
    · rename_i e
      rw [ite_eq_right e]
      split at hg
      · rename_i e
        rw [ite_eq_left e]
        exact isym os hg
      · contradiction

def pieceCheck (cs : Chars) (ts : Toks) : Bool :=
  match through cs false [] [] with
  | none => false
  | some gs => gs.reverse.all Glyph.ok && words gs.reverse == ts

theorem literal (h : pieceCheck cs ts = true) : Piece cs ts := by
  unfold pieceCheck at h
  split at h
  · contradiction
  · rename_i gs he
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
    refine ⟨gs.reverse,⟨?_,h.1⟩,h.2⟩
    intro rest acc
    rw [List.reverse_reverse]
    exact through_sound he rest acc

#assert_axioms Piece.segment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Piece.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
