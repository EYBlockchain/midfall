import Midfall.Compiler.Backend.Boundary

/-!
Compositional evaluation of the lossless token scanner. No parser
state survives a newline, including lookahead into a long quoted literal.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


namespace Exact
open Parity

set_option maxHeartbeats 1100000

private theorem base (w : Chars) (out acc : List Token) (tail : Chars) :
    scan ('\n' :: tail) false w (out ++ acc) =
      (scan [] false w out).bind (fun ts => scan tail false [] (ts.reverse ++ acc)) := by
  rw [scan.eq_10 _ _ _ _ (by intros; contradiction) (by intros; contradiction) (by intros; contradiction) (by intros; contradiction)
    (by intros; contradiction) (by decide),scan.eq_2,parityFlush]
  cases flush w out with
  | none => rfl
  | some ts =>
    simp only [Option.map_some,Option.bind_some,List.reverse_reverse]
    rfl

theorem append (xs : Chars) (c : Bool) (w : Chars) (out acc : List Token) (tail : Chars) :
    scan (xs ++ '\n' :: tail) c w (out ++ acc) =
      (scan xs c w out).bind (fun ts => scan tail false [] (ts.reverse ++ acc)) := by
  induction xs,c,w,out using scan.induct with
  | case1 w ts =>
    rw [List.nil_append,scan.eq_3,scan.eq_1,lineFlush]
    simp only [beq_self_eq_true,ite_true,Option.bind_some,List.reverse_reverse]
  | case2 w ts => exact base w ts acc tail
  | case3 c cs w ts hc ih =>
    simp only [List.cons_append,scan.eq_3,hc,ite_true,lineFlush]
    exact ih
  | case4 c cs w ts hc hd ih =>
    rw [List.cons_append,scan.eq_3,scan.eq_3,ite_eq_right hc,ite_eq_right hc,
      ite_eq_left hd,ite_eq_left hd]
    exact ih
  | case5 c cs w ts hc hd =>
    rw [List.cons_append,scan.eq_3,scan.eq_3,ite_eq_right hc,ite_eq_right hc,
      ite_eq_right hd,ite_eq_right hd]
    rfl
  | case6 cs w ts ih | case7 cs w ts ih | case8 cs w ts ih | case9 cs w ts ih | case10 cs w ts ih =>
    simp only [List.cons_append,scan.eq_4,scan.eq_5,scan.eq_6,scan.eq_7,scan.eq_8,parityFlush]
    cases flush w ts with
    | none => rfl
    | some zs => exact ih zs

  | case11 cs w ts h1 h2 =>
    have la : "memory-safe\"".toList.length = 12 := by decide
    have lb : "invalid vk\"".toList.length = 11 := by decide
    rw [List.cons_append,scan.eq_9,scan.eq_9,parityFlush,quoted la (by decide),
      quoted lb (by decide)]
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
        · rfl
  | case12 c cs w ts h1 h2 h3 h4 h5 h6 hc ih =>
    rw [List.cons_append,scan.eq_10 _ _ _ _ (no_pair h1 (by decide) _) (no_pair h2 (by decide) _)
      (no_pair h3 (by decide) _) (no_pair h4 (by decide) _) (no_pair h5 (by decide) _) h6,
      scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_left hc,ite_eq_left hc]
    exact ih
  | case13 c cs w ts h1 h2 h3 h4 h5 h6 hc ih1 ih2 =>
    rw [List.cons_append,scan.eq_10 _ _ _ _ (no_pair h1 (by decide) _) (no_pair h2 (by decide) _)
      (no_pair h3 (by decide) _) (no_pair h4 (by decide) _) (no_pair h5 (by decide) _) h6,
      scan.eq_10 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_right hc,ite_eq_right hc,parityFlush]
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

end Exact
end Midfall.CheckedGenerator.Backend.Lex
