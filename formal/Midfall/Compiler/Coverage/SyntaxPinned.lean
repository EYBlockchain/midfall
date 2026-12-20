import Midfall.Compiler.Coverage.SyntaxHeader

/-!
The two-address shell admits one extra quoted error literal. It preserves
the original lexical projection on every well-scanned common fragment.
A newline still separates any two fragments, including constructor code.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Pinned

open Backend.Lex (Chars no_pair quoted short parityFlush lineFlush)
open Parity (Token flush)
open Decider.Shell

set_option maxHeartbeats 1300000

variable {xs ys : Chars} {ts us : List Token}

theorem common (xs : Chars) (c : Bool) (w : Chars) (acc : List Token)
    (h : Parity.scan xs c w acc = some ts) : readTokens xs c w acc = some ts := by
  induction xs,c,w,acc using Parity.scan.induct with
  | case1 w us =>
    rw [Parity.scan.eq_1] at h
    rw [readTokens.eq_1,h]
  | case2 w us =>
    rw [Parity.scan.eq_2] at h
    rw [readTokens.eq_2,h]
  | case3 c cs w us hc ih =>
    rw [Parity.scan.eq_3,ite_eq_left hc] at h
    rw [readTokens.eq_3,ite_eq_left hc]
    exact ih h
  | case4 c cs w us hc hd ih =>
    rw [Parity.scan.eq_3,ite_eq_right hc,ite_eq_left hd] at h
    rw [readTokens.eq_3,ite_eq_right hc,ite_eq_left hd]
    exact ih h
  | case5 c cs w us hc hd =>
    rw [Parity.scan.eq_3,ite_eq_right hc,ite_eq_right hd] at h
    contradiction
  | case6 cs w us ih | case7 cs w us ih | case8 cs w us ih | case9 cs w us ih | case10 cs w us ih =>
    simp only [Parity.scan.eq_4,Parity.scan.eq_5,Parity.scan.eq_6,Parity.scan.eq_7,Parity.scan.eq_8] at h
    simp only [readTokens.eq_4,readTokens.eq_5,readTokens.eq_6,readTokens.eq_7,readTokens.eq_8]
    obtain ⟨zs,hz,h⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨zs,hz,ih zs h⟩
  | case11 cs w us h1 h2 =>
    rw [Parity.scan.eq_9] at h
    rw [readTokens.eq_9]
    obtain ⟨zs,hz,h⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨zs,hz,?_⟩
    split at h
    · rename_i hq
      rw [ite_eq_left hq]
      exact h1 zs h
    · rename_i hq
      rw [ite_eq_right hq]
      split at h
      · rename_i hq
        rw [ite_eq_left hq]
        exact h2 zs h
      · contradiction
  | case12 c cs w us h1 h2 h3 h4 h5 h6 hc ih =>
    rw [Parity.scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_left hc] at h
    rw [readTokens.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_left hc]
    exact ih h
  | case13 c cs w us h1 h2 h3 h4 h5 h6 hc ih1 ih2 =>
    rw [Parity.scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_right hc] at h
    rw [readTokens.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_right hc]
    obtain ⟨zs,hz,h⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨zs,hz,?_⟩
    split at h
    · rename_i hq
      rw [ite_eq_left hq]
      exact ih1 zs h
    · rename_i hq
      rw [ite_eq_right hq]
      split at h
      · rename_i hq
        rw [ite_eq_left hq]
        exact ih2 zs h
      · contradiction

private theorem base (w : Chars) (out acc : List Token) (tail : Chars) :
    readTokens ('\n' :: tail) false w (out ++ acc) =
      (readTokens [] false w out).bind (fun ts => readTokens tail false [] (ts.reverse ++ acc)) := by
  rw [readTokens.eq_10 _ _ _ _ (by intros; contradiction) (by intros; contradiction) (by intros; contradiction) (by intros; contradiction)
    (by intros; contradiction) (by decide),readTokens.eq_2,parityFlush]
  cases flush w out with
  | none => rfl
  | some ts =>
    simp only [Option.map_some,Option.bind_some,List.reverse_reverse]
    rfl

theorem append (xs : Chars) (c : Bool) (w : Chars) (out acc : List Token) (tail : Chars) :
    readTokens (xs ++ '\n' :: tail) c w (out ++ acc) =
      (readTokens xs c w out).bind (fun ts => readTokens tail false [] (ts.reverse ++ acc)) := by
  induction xs,c,w,out using readTokens.induct with
  | case1 w ts =>
    rw [List.nil_append,readTokens.eq_3,readTokens.eq_1,lineFlush]
    simp only [beq_self_eq_true,ite_true,Option.bind_some,List.reverse_reverse]
  | case2 w ts => exact base w ts acc tail
  | case3 c cs w ts hc ih =>
    simp only [List.cons_append,readTokens.eq_3,hc,ite_true,lineFlush]
    exact ih
  | case4 c cs w ts hc hd ih =>
    rw [List.cons_append,readTokens.eq_3,readTokens.eq_3,ite_eq_right hc,ite_eq_right hc,
      ite_eq_left hd,ite_eq_left hd]
    exact ih
  | case5 c cs w ts hc hd =>
    rw [List.cons_append,readTokens.eq_3,readTokens.eq_3,ite_eq_right hc,ite_eq_right hc,
      ite_eq_right hd,ite_eq_right hd]
    rfl
  | case6 cs w ts ih | case7 cs w ts ih | case8 cs w ts ih | case9 cs w ts ih | case10 cs w ts ih =>
    simp only [List.cons_append,readTokens.eq_4,readTokens.eq_5,readTokens.eq_6,readTokens.eq_7,readTokens.eq_8,parityFlush]
    cases flush w ts with
    | none => rfl
    | some zs => exact ih zs

  | case11 cs w ts h1 h2 h3 =>
    have la : "memory-safe\"".toList.length = 12 := by decide
    have lb : "invalid vk\"".toList.length = 11 := by decide
    have lc : "invalid quotient\"".toList.length = 17 := by decide
    rw [List.cons_append,readTokens.eq_9,readTokens.eq_9,parityFlush,quoted la (by decide),
      quoted lb (by decide),quoted lc (by decide)]
    cases flush w ts with
    | none => rfl
    | some zs =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      split
      · rename_i h
        rw [List.drop_append_of_le_length (short h la)]
        exact h1 zs
      · split
        · rename_i h
          rw [List.drop_append_of_le_length (short h lb)]
          exact h2 zs
        · split
          · rename_i h
            rw [List.drop_append_of_le_length (short h lc)]
            exact h3 zs
          · rfl
  | case12 c cs w ts h1 h2 h3 h4 h5 h6 hc ih =>
    rw [List.cons_append,readTokens.eq_10 _ _ _ _ (no_pair h1 (by decide) _) (no_pair h2 (by decide) _)
      (no_pair h3 (by decide) _) (no_pair h4 (by decide) _) (no_pair h5 (by decide) _) h6,
      readTokens.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_left hc,ite_eq_left hc]
    exact ih
  | case13 c cs w ts h1 h2 h3 h4 h5 h6 hc ih1 ih2 =>
    rw [List.cons_append,readTokens.eq_10 _ _ _ _ (no_pair h1 (by decide) _) (no_pair h2 (by decide) _)
      (no_pair h3 (by decide) _) (no_pair h4 (by decide) _) (no_pair h5 (by decide) _) h6,
      readTokens.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_right hc,ite_eq_right hc,parityFlush]
    cases flush w ts with
    | none => rfl
    | some zs =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      split
      · exact ih1 zs
      · split
        · exact ih2 zs
        · rfl

#assert_axioms append [propext, Classical.choice, Quot.sound] native []
theorem line (xs : Chars) (out : List Token) :
    readTokens (xs ++ ['\n']) false [] out = readTokens xs false [] out := by
  have h := append xs false [] out [] []
  rw [List.append_nil] at h
  rw [h]
  cases readTokens xs false [] out with
  | none => rfl
  | some ts =>
    rw [Option.bind_some,List.append_nil,readTokens.eq_2]
    change some ts.reverse.reverse = _
    rw [List.reverse_reverse]

theorem out (xs : Chars) (out : List Token) :
    readTokens xs false [] out =
      (readTokens xs false [] []).map (out.reverse ++ ·) := by
  have h := append xs false [] [] out []
  rw [List.nil_append,line] at h
  rw [h]
  cases readTokens xs false [] [] with
  | none => rfl
  | some ts =>
    rw [Option.bind_some,readTokens.eq_2]
    change some (ts.reverse ++ out).reverse = _
    rw [List.reverse_append,List.reverse_reverse]
    rfl

theorem join {xs ys : Chars} {as bs : List Token}
    (h : readTokens xs false [] [] = some as) (g : readTokens ys false [] [] = some bs) :
    readTokens (Backend.Lex.join xs ys) false [] [] = some (as ++ bs) := by
  have eq := append xs false [] [] [] ys
  rw [List.nil_append,h,Option.bind_some,List.append_nil,out ys,g,List.reverse_reverse] at eq
  exact eq


#assert_axioms common [propext, Classical.choice, Quot.sound] native []
#assert_axioms join [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Pinned
