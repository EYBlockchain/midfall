import Midfall.Proofs.Text.Lex

/-!
# Midfall.Proofs.Text.Lines: lines, comments, and the ways the printer joins them

## Purpose
The printer returns a list of lines and continues the last one again and again (`glue`, `cat` of
`Midfall.Gen.Print`). This file has the two predicates that the induction on trees carries, "these
lines have these tokens", and proves that `glue` and `cat` keep them. Layer 6 (`Proofs`) of
SPEC §5.3.

## Main definitions
* `LineIs`: a line has these tokens once its comment is dropped. `Lines`: a list of lines has.
* `Reads`: a string without a comment has these tokens.
* `Code`: lines of which the last has no comment, so that more can be put behind it.
* `noteTail`: a comment as the printer puts it at the end of a line.

## Main statements
* `dropComment_append`, `dropComment_append_noteTail`: a comment is dropped where it is put.
* `Reads.append`: two strings. `Code.glue`: a string behind lines. `Code.cat`: lines behind lines.

## Proof strategy
What makes joining safe is a condition at the junction (`Starts`, `Ends` of
`Midfall.Proofs.Text.Lex`), and that nothing is put behind a comment: `Code` records the second.
That two comments one behind the other still tell solc nothing (`inert_append_cons`) is because a
space or a slash stands between them, and `@solidity` has neither.

## Assumptions
None.

## References
SPEC §9, "Text to tree"; PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Text
open Midfall.Ir Midfall.Spec.Text Midfall.Gen
open Tok (ident punct)
variable {T : Table} {cm : Bool}

/-! ### Comments -/

/-- A word that occurs in `a ++ c :: b` and has no `c` occurs in `a` or in `b`. -/
theorem infix_append_cons {p a b : List Char} {c : Char} (hc : c ∉ p)
    (h : p <:+: a ++ c :: b) : p <:+: a ∨ p <:+: b := by
  obtain ⟨u, v, h⟩ := h
  rcases List.append_eq_append_iff.1 h with ⟨w, h1, h2⟩ | ⟨w, h1, h2⟩
  · exact .inl ⟨u, w, h1.symm⟩
  · cases w with
    | nil => exact .inl ⟨u, [], by simpa using h1⟩
    | cons d w =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h2
        rcases List.append_eq_append_iff.1 h1 with ⟨z, h3, h4⟩ | ⟨z, h3, h4⟩
        · exact absurd (by simp [h4]) hc
        · cases z with
          | nil => exact absurd (by rw [← List.nil_append p, ← h4]; exact .head _) hc
          | cons e z =>
              obtain ⟨rfl, rfl⟩ := List.cons.inj h4
              exact .inr ⟨z, v, rfl⟩

/-- Two comments put together with a space or a slash between them. -/
theorem inert_append_cons {a b : List Char} {c : Char} (hc : c = ' ' ∨ c = '/')
    (ha : isInert a = true) (hb : isInert b = true) : isInert (a ++ c :: b) = true := by
  simp only [isInert, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ha hb ⊢
  refine ⟨?_, fun h => ?_⟩
  · rw [List.any_append, ha.1, List.any_cons, hb.1]
    rcases hc with rfl | rfl <;> rfl
  · rcases infix_append_cons (by rcases hc with rfl | rfl <;> decide) h with h | h
    · exact ha.2 h
    · exact hb.2 h

/-- A space or a slash in front changes nothing. -/
theorem inert_cons {b : List Char} {c : Char} (hc : c = ' ' ∨ c = '/')
    (hb : isInert b = true) : isInert (c :: b) = true := inert_append_cons (a := []) hc rfl hb

/-- What `post` and `cmt` print: spaces, two slashes, a space, the comment. -/
def noteTail (g : Nat) (s : List Char) : List Char := List.replicate g ' ' ++ '/' :: '/' :: ' ' :: s

/-- What is printed for a comment tells solc nothing, if the comment does not. -/
theorem inert_noteTail {g : Nat} {s : List Char} (hs : isInert s = true) :
    isInert (noteTail g s) = true := by
  have h : isInert ('/' :: '/' :: ' ' :: s) = true :=
    inert_cons (.inr rfl) (inert_cons (.inr rfl) (inert_cons (.inl rfl) hs))
  induction g with
  | zero => exact h
  | succ g ih => exact inert_cons (.inl rfl) ih

/-- The same when it is put behind another comment. -/
theorem inert_append_noteTail {a s : List Char} {g : Nat} (ha : isInert a = true)
    (hs : isInert s = true) : isInert (a ++ noteTail g s) = true := by
  cases g with
  | zero =>
      exact inert_append_cons (.inr rfl) ha (inert_cons (.inr rfl) (inert_cons (.inl rfl) hs))
  | succ g => exact inert_append_cons (.inl rfl) ha (inert_noteTail hs)

/-- Without a slash nothing is dropped, and what follows is treated as if it stood alone. -/
theorem dropComment_append {a : List Char} (h : '/' ∉ a) (b : List Char) :
    dropComment (a ++ b) = a ++ dropComment b := by
  induction a with
  | nil => rfl
  | cons c a ih =>
      simp only [List.mem_cons, not_or] at h
      rw [List.cons_append, dropComment.eq_2, ih h.2, List.cons_append]
      rintro cs rfl; exact absurd rfl h.1

/-- A line without a slash has no comment. -/
theorem dropComment_id {a : List Char} (h : '/' ∉ a) : dropComment a = a := by
  have := dropComment_append h []; simpa [dropComment] using this

/-- A comment at the end of a line, `g` spaces before it. -/
theorem dropComment_noteTail {g : Nat} {s : List Char} (hs : isInert s = true) :
    dropComment (noteTail g s) = List.replicate g ' ' := by
  rw [noteTail, dropComment_append (by simp [List.mem_replicate]), dropComment.eq_1,
    ite_eq_left (inert_cons (.inl rfl) hs), List.append_nil]

/-- A comment put behind a line that may have one already. -/
theorem dropComment_append_noteTail {l s : List Char} {g : Nat} (h : '/' ∉ dropComment l)
    (hs : isInert s = true) :
    ∃ k, dropComment (l ++ noteTail g s) = dropComment l ++ List.replicate k ' ' := by
  fun_induction dropComment l with
  | case1 cs hi =>
      exact ⟨0, by simp [dropComment, inert_append_noteTail hi hs]⟩
  | case2 cs hi => simp at h
  | case3 c cs hc ih =>
      simp only [List.mem_cons, not_or] at h
      obtain ⟨k, hk⟩ := ih h.2
      refine ⟨k, ?_⟩
      rw [List.cons_append, dropComment.eq_2, hk, List.cons_append]
      rintro cs' rfl; exact absurd rfl h.1
  | case4 => exact ⟨g, by rw [List.nil_append, dropComment_noteTail hs]; rfl⟩

/-- No line end in what is inert; so a printed comment stays on its line. -/
theorem not_newline_of_inert {s : List Char} (hs : isInert s = true) : '\n' ∉ s := by
  intro h
  simp only [isInert, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hs
  exact hs.1 _ h rfl

/-! ### Lines and their tokens -/

/-- **The line `l` has the tokens `ts`** once its comment is dropped; and, for `cm = false`, it has
    no comment. -/
structure LineIs (T : Table) (cm : Bool) (l : String) (ts : List Tok) : Prop where
  /-- The tokens. -/
  toks : lex T [] (dropComment l.toList) = some ts
  /-- It is one line. -/
  one : '\n' ∉ l.toList
  /-- No comment. -/
  bare : cm = false → '/' ∉ l.toList

/-- The lines `ls` together have the tokens `ts`. -/
inductive Lines (T : Table) (cm : Bool) : List String → List Tok → Prop
  /-- No line. -/
  | nil : Lines T cm [] []
  /-- A line and more. -/
  | cons {l : String} {ls : List String} {ts us : List Tok} :
      LineIs T cm l ts → Lines T cm ls us → Lines T cm (l :: ls) (ts ++ us)

/-- The string `s` has the tokens `ts` and no comment. -/
def Reads (T : Table) (s : String) (ts : List Tok) : Prop := lex T [] s.toList = some ts

/-- **Lines whose last one can be continued**, because it has no comment. -/
def Code (T : Table) (cm : Bool) (ls : List String) (ts : List Tok) : Prop :=
  ∃ p l us vs, ls = p ++ [l] ∧ Lines T cm p us ∧ Reads T l vs ∧ ts = us ++ vs

/-- A string that has tokens has no slash and is one line. -/
theorem Reads.no_slash {s : String} {ts : List Tok} (h : Reads T s ts) :
    '/' ∉ s.toList ∧ '\n' ∉ s.toList :=
  ⟨fun hc => absurd (lex_chars h _ hc) (by decide), fun hc => absurd (lex_chars h _ hc) (by decide)⟩

/-- A string without a comment, as a line. -/
theorem Reads.line {s : String} {ts : List Tok} (h : Reads T s ts) : LineIs T cm s ts :=
  ⟨by rw [dropComment_id h.no_slash.1]; exact h, h.no_slash.2, fun _ => h.no_slash.1⟩

/-- One line. -/
theorem Lines.one {l : String} {ts : List Tok} (h : LineIs T cm l ts) : Lines T cm [l] ts := by
  simpa using Lines.cons h .nil

/-- Lines, then lines. -/
theorem Lines.append {p q : List String} {ts us : List Tok} (hp : Lines T cm p ts)
    (hq : Lines T cm q us) : Lines T cm (p ++ q) (ts ++ us) := by
  induction hp with
  | nil => simpa using hq
  | cons h _ ih => simpa [List.append_assoc] using Lines.cons h ih

/-- One string without a comment can be continued. -/
theorem Reads.code {s : String} {ts : List Tok} (h : Reads T s ts) : Code T cm [s] ts :=
  ⟨[], s, [], ts, rfl, .nil, h, rfl⟩

/-- Lines that can be continued are lines. -/
theorem Code.lines {ls : List String} {ts : List Tok} (h : Code T cm ls ts) : Lines T cm ls ts := by
  obtain ⟨p, l, us, vs, rfl, hp, hl, rfl⟩ := h
  exact hp.append (.one hl.line)

/-- Lines, then lines that can be continued. -/
theorem Lines.code {p q : List String} {ts us : List Tok} (hp : Lines T cm p ts)
    (hq : Code T cm q us) : Code T cm (p ++ q) (ts ++ us) := by
  obtain ⟨p', l, us, vs, rfl, hp', hl, rfl⟩ := hq
  exact ⟨p ++ p', l, _, vs, by simp, hp.append hp', hl, by simp⟩

/-- Two strings put together, where one has no word character at the junction. -/
theorem Reads.append {a b : String} {ts us : List Tok} (ha : Reads T a ts) (hb : Reads T b us)
    (h : Starts b.toList ∨ Ends a.toList) : Reads T (a ++ b) (ts ++ us) := by
  rw [Reads, String.toList_append]
  exact lex_append ha hb (by simp) (by simpa using h)

/-- `glue` changes the last line. -/
theorem glue_concat (p : List String) (l s : String) : glue (p ++ [l]) s = p ++ [l ++ s] := by
  induction p with
  | nil => rfl
  | cons a p ih =>
      cases p with
      | nil => rfl
      | cons b p => simpa [glue] using ih

/-- **A string put behind lines.** -/
theorem Code.glue {ls : List String} {s : String} {ts us : List Tok} (h : Code T cm ls ts)
    (hs : Reads T s us) (hj : Starts s.toList) : Code T cm (glue ls s) (ts ++ us) := by
  obtain ⟨p, l, us, vs, rfl, hp, hl, rfl⟩ := h
  exact ⟨p, l ++ s, us, _, glue_concat p l s, hp, hl.append hs (.inl hj), by simp⟩

/-- **Lines put behind lines**, the first of the second continuing the last of the first. -/
theorem Code.cat {p q : List String} {ts us : List Tok} (hp : Code T cm p ts) (hq : Code T cm q us)
    (hj : (∀ l ∈ q.head?, Starts l.toList) ∨ ∀ l ∈ p.getLast?, Ends l.toList) :
    Code T cm (cat p q) (ts ++ us) := by
  obtain ⟨p, l, t₁, t₂, rfl, hp, hl, rfl⟩ := hp
  obtain ⟨q, m, u₁, u₂, rfl, hq, hm, rfl⟩ := hq
  have hj' : ∀ r, r ∈ (q ++ [m]).head? → Starts r.toList ∨ Ends l.toList := fun r hr =>
    hj.imp (fun h => h r hr) (fun h => h l (by simp))
  cases hq with
  | nil =>
      refine ⟨p, l ++ m, t₁, t₂ ++ u₂, ?_, hp, hl.append hm (hj' m rfl), by simp⟩
      simp [Gen.cat, glue_concat]
  | @cons r q u v hr hq =>
      have hs : LineIs T cm (l ++ r) (t₂ ++ u) := by
        have h1 := hl.no_slash
        refine ⟨?_, by simp [h1.2, hr.one], fun h => by simp [h1.1, hr.bare h]⟩
        rw [String.toList_append, dropComment_append h1.1]
        refine lex_append hl hr.toks (by simp) ?_
        rcases hj' r rfl with h | h
        · left
          intro c hc
          refine h c ?_
          revert hc
          fun_cases dropComment r.toList <;> simp_all
        · exact .inr (by simpa using h)
      refine ⟨p ++ (l ++ r) :: q, m, t₁ ++ ((t₂ ++ u) ++ v), u₂, ?_, hp.append (.cons hs hq), hm,
        by simp⟩
      simp [Gen.cat, glue_concat]

end Midfall.Proofs.Text
