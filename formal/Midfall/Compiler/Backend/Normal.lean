import Midfall.Compiler.Backend.Boundary

/-!
Compositional evaluation of the normalized source scanner. No parser
state survives a newline, including lookahead into a long quoted literal.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


namespace Normal
open Source

set_option maxHeartbeats 1100000

private theorem base (w : Chars) (out acc : List String) (tail : Chars) :
    scan ('\n' :: tail) false w (out ++ acc) =
      (scan [] false w out).bind (fun ts => scan tail false [] (ts.reverse ++ acc)) := by
  rw [scan.eq_9 _ _ _ _ (by intros; contradiction) (by intros; contradiction) (by intros; contradiction) (by intros; contradiction)
    (by intros; contradiction) (by decide),scan.eq_1,sourceFlush]
  cases flush w out with
  | none => rfl
  | some ts =>
    simp only [Option.map_some,Option.bind_some,List.reverse_reverse]
    rfl

theorem append (xs : Chars) (c : Bool) (w : Chars) (out acc : List String) (tail : Chars)
    (h : c = true → w = []) :
    scan (xs ++ '\n' :: tail) c w (out ++ acc) =
      (scan xs c w out).bind (fun ts => scan tail false [] (ts.reverse ++ acc)) := by
  induction xs,c,w,out using scan.induct with
  | case1 c w out =>
    cases c with
    | false => exact base w out acc tail
    | true =>
      rw [h rfl,List.nil_append,scan.eq_2,scan.eq_1]
      simp only [beq_self_eq_true,ite_true,show flush [] out = some out from rfl,
        Option.map_some,Option.bind_some,List.reverse_reverse]
  | case2 c cs w ts hc ih =>
    simp only [List.cons_append,scan.eq_2,hc,ite_true]
    exact ih (by simp)
  | case3 c cs w ts hc hd ih =>
    rw [List.cons_append,scan.eq_2,scan.eq_2,ite_eq_right hc,ite_eq_right hc,
      ite_eq_left hd,ite_eq_left hd]
    exact ih h
  | case4 c cs w ts hc hd =>
    rw [List.cons_append,scan.eq_2,scan.eq_2,ite_eq_right hc,ite_eq_right hc,
      ite_eq_right hd,ite_eq_right hd]
    rfl
  | case5 cs w ts ih | case6 cs w ts ih | case7 cs w ts ih | case8 cs w ts ih | case9 cs w ts ih =>
    simp only [List.cons_append,scan.eq_3,scan.eq_4,scan.eq_5,scan.eq_6,scan.eq_7,sourceFlush]
    cases flush w ts with
    | none => rfl
    | some zs => exact ih zs (by simp)

  | case10 cs w ts h1 h2 =>
    have la : "memory-safe\"".toList.length = 12 := by decide
    have lb : "invalid vk\"".toList.length = 11 := by decide
    rw [List.cons_append,scan.eq_8,scan.eq_8,sourceFlush,quoted la (by decide),
      quoted lb (by decide)]
    cases flush w ts with
    | none => rfl
    | some zs =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      split
      · rename_i h
        rw [List.drop_append_of_le_length (short h la)]
        exact h1 zs (by simp)
      · split
        · rename_i h
          rw [List.drop_append_of_le_length (short h lb)]
          exact h2 zs (by simp)
        · rfl
  | case11 c cs w ts h1 h2 h3 h4 h5 h6 hc ih =>
    rw [List.cons_append,scan.eq_9 _ _ _ _ (no_pair h1 (by decide) _) (no_pair h2 (by decide) _)
      (no_pair h3 (by decide) _) (no_pair h4 (by decide) _) (no_pair h5 (by decide) _) h6,
      scan.eq_9 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_left hc,ite_eq_left hc]
    exact ih (by simp)
  | case12 c cs w ts h1 h2 h3 h4 h5 h6 hc ih1 ih2 =>
    rw [List.cons_append,scan.eq_9 _ _ _ _ (no_pair h1 (by decide) _) (no_pair h2 (by decide) _)
      (no_pair h3 (by decide) _) (no_pair h4 (by decide) _) (no_pair h5 (by decide) _) h6,
      scan.eq_9 _ _ _ _ h1 h2 h3 h4 h5 h6,ite_eq_right hc,ite_eq_right hc,sourceFlush]
    cases flush w ts with
    | none => rfl
    | some zs =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some]
      split
      · exact ih1 zs (by simp)
      · split
        · exact ih2 zs (by simp)
        · rfl

#assert_axioms append [propext, Classical.choice, Quot.sound] native []

end Normal
end Midfall.CheckedGenerator.Backend.Lex
