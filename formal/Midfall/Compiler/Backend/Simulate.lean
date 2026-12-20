import Midfall.Compiler.Backend.Dual

/-!
Soundness of joint scanning. The lossless scanner takes comments
through the end of the line. The normalized scanner erases those
comments while preserving all token boundaries.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex.Local

open Midfall Midfall.Generator


open Scope.Grammar
open Parity (Token)

set_option maxHeartbeats 1500000

private theorem singleton (c : Char) :
    (Glyph.symbol (String.singleton c)).words = [String.singleton c] := by
  have hc {s : String} (h : s.length = 2) : String.singleton c ≠ s := by
    intro he
    rw [←he,String.length_singleton] at h
    contradiction
  simp only [Glyph.words,beq_iff_eq,hc (s := ":=") (by decide),hc (s := "->") (by decide),
    ite_false]

theorem simulate {xs : Chars} {b : Bool} {w : Chars} {out gs : List Glyph}
    (h : scan xs b w out = some gs) :
    Parity.scan xs b w (out.map Glyph.token) = some (gs.map Glyph.token) ∧
    Source.scan xs b (if b then [] else w) (rev out) = some (words gs) := by
  induction xs,b,w,out using scan.induct with
  | case1 w ts =>
    rw [scan.eq_1] at h
    cases h
    rw [Parity.scan.eq_1,Source.scan.eq_1,note_token,List.map_reverse]
    refine ⟨rfl,?_⟩
    change some (rev ts).reverse = _
    rw [←note_words w ts,rev,List.reverse_reverse]
  | case2 w ts =>
    rw [scan.eq_2] at h
    obtain ⟨os,hf,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hp,hs⟩ := flush_token hf
    rw [Parity.scan.eq_2,Source.scan.eq_1,hp,List.map_reverse]
    simp only [Bool.false_eq_true,ite_false,hs,Option.map_some]
    rw [rev,List.reverse_reverse]
    trivial
  | case3 c cs w ts hc ih =>
    rw [scan.eq_3,ite_eq_left hc] at h
    rw [Parity.scan.eq_3,Source.scan.eq_2,ite_eq_left hc,ite_eq_left hc,note_token,
      ←note_words w ts]
    exact ih h
  | case4 c cs w ts hc hd ih =>
    rw [scan.eq_3,ite_eq_right hc,ite_eq_left hd] at h
    rw [Parity.scan.eq_3,Source.scan.eq_2,ite_eq_right hc,ite_eq_right hc,ite_eq_left hd]
    change (Parity.scan cs true (c :: w) _ = _ ∧
      (if Parity.commentChar c then Source.scan cs true [] (rev ts) else none) = _)
    rw [ite_eq_left hd]
    exact ih h
  | case5 c cs w ts hc hd =>
    rw [scan.eq_3,ite_eq_right hc,ite_eq_right hd] at h
    contradiction
  | case6 cs w ts ih =>
    rw [scan.eq_4] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hp,hs⟩ := flush_token hf
    have k := ih os hg
    simp only [Bool.false_eq_true,ite_false,Parity.scan.eq_4,Source.scan.eq_3,hp,hs,
      Option.bind_eq_bind,Option.bind_some]
    exact k
  | case7 cs w ts ih =>
    rw [scan.eq_5] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hp,hs⟩ := flush_token hf
    have k := ih os hg
    rw [rev_cons] at k
    simp only [Bool.false_eq_true,ite_false,Parity.scan.eq_5,Source.scan.eq_4,hp,hs,
      Option.bind_eq_bind,Option.bind_some]
    exact k
  | case8 cs w ts ih =>
    rw [scan.eq_6] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hp,hs⟩ := flush_token hf
    have k := ih os hg
    rw [rev_cons] at k
    simp only [Bool.false_eq_true,ite_false,Parity.scan.eq_6,Source.scan.eq_5,hp,hs,
      Option.bind_eq_bind,Option.bind_some]
    exact k
  | case9 cs w ts ih =>
    rw [scan.eq_7] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hp,hs⟩ := flush_token hf
    have k := ih os hg
    rw [rev_cons] at k
    simp only [Bool.false_eq_true,ite_false,Parity.scan.eq_7,Source.scan.eq_6,hp,hs,
      Option.bind_eq_bind,Option.bind_some]
    exact k
  | case10 cs w ts ih =>
    rw [scan.eq_8] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hp,hs⟩ := flush_token hf
    have k := ih os hg
    rw [rev_cons] at k
    simp only [Bool.false_eq_true,ite_false,Parity.scan.eq_8,Source.scan.eq_7,hp,hs,
      Option.bind_eq_bind,Option.bind_some]
    exact k

  | case11 cs w ts im iv =>
    rw [scan.eq_9] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hp,hs⟩ := flush_token hf
    simp only [Bool.false_eq_true,ite_false,Parity.scan.eq_9,Source.scan.eq_8,hp,hs,
      Option.bind_eq_bind,Option.bind_some]
    split at hg
    · rename_i he
      rw [ite_eq_left he,ite_eq_left he]
      have k := im os hg
      rw [rev_cons] at k
      exact k
    · rename_i he
      rw [ite_eq_right he,ite_eq_right he]
      split at hg
      · rename_i he
        rw [ite_eq_left he,ite_eq_left he]
        have k := iv os hg
        rw [rev_cons] at k
        exact k
      · contradiction
  | case12 c cs w ts h1 h2 h3 h4 h5 h6 hi ih =>
    have hw : Parity.wordChar c w = true := by simp only [Parity.wordChar,hi,Bool.true_or]
    rw [scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_left hi] at h
    rw [Parity.scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,Source.scan.eq_9 _ _ _ _ h1 h2 h3 h4 h5 h6,
      ite_eq_left hw,ite_eq_left hi]
    exact ih h
  | case13 c cs w ts h1 h2 h3 h4 h5 h6 hi hd =>
    rw [scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_right hi,ite_eq_left hd] at h
    contradiction
  | case14 c cs w ts h1 h2 h3 h4 h5 h6 hi hd iw isym =>
    have hw : ¬Parity.wordChar c w = true := by
      rw [Parity.wordChar,Bool.or_eq_true]
      exact fun e => e.elim hi hd
    rw [scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_right hi,ite_eq_right hd] at h
    obtain ⟨os,hf,hg⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hp,hs⟩ := flush_token hf
    rw [Parity.scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,Source.scan.eq_9 _ _ _ _ h1 h2 h3 h4 h5 h6,
      ite_eq_right hw,ite_eq_right hi]
    simp only [Bool.false_eq_true,ite_false,hp,hs,Option.bind_eq_bind,Option.bind_some]
    split at hg
    · rename_i he
      rw [ite_eq_left he,ite_eq_left he]
      exact iw os hg
    · rename_i he
      rw [ite_eq_right he,ite_eq_right he]
      split at hg
      · rename_i he
        rw [ite_eq_left he,ite_eq_left he]
        have k := isym os hg
        rw [rev_cons,singleton] at k
        exact k
      · contradiction

def verified (cs : Chars) (expected : Source.Toks) : Bool :=
  match scan cs false [] [] with
  | some gs => gs.all Glyph.ok && words gs == expected
  | none => false

theorem verified_ok {cs : Chars} {ws : Source.Toks} (h : verified cs ws = true) :
    Segment cs ws := by
  unfold verified at h
  split at h
  · rename_i gs he
    rw [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
    obtain ⟨hp,hs⟩ := simulate he
    rw [←h.2]
    refine ⟨_,⟨hs,hp,words_eq gs⟩,?_⟩
    rw [←ordinary_iff,List.all_eq_true]
    intro t ht
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ht
    exact Glyph.sound (h.1 g hg)
  · contradiction

#assert_axioms verified_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex.Local
