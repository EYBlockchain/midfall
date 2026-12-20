import Midfall.Compiler.Parity.Lexer

/-!
A newline is a complete lexical boundary for both scanners. Neither a
quoted literal nor a compound operator can cross the boundary.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


abbrev Chars := List Char

theorem no_pair {xs : Chars} {c a b : Char}
    (h : ∀ us, c = a → xs = b :: us → False) (hb : '\n' ≠ b) (tail : Chars) :
    ∀ us, c = a → xs ++ '\n' :: tail = b :: us → False := by
  intro us hc e
  cases xs with
  | nil => exact hb (List.cons.inj e).1
  | cons x xs =>
    rw [List.cons_append] at e
    exact h xs hc (by rw [(List.cons.inj e).1])

theorem quoted {ds : Chars} {n : Nat} (hn : ds.length = n) (hnl : '\n' ∉ ds)
    (xs tail : Chars) :
    ((xs ++ '\n' :: tail).take n == ds) = (xs.take n == ds) := by
  by_cases h : n ≤ xs.length
  · rw [List.take_append_of_le_length h]
  have ne : xs.take n ≠ ds := by
    intro he
    have he' := congrArg List.length he
    rw [List.length_take] at he'
    omega
  have ne' : (xs ++ '\n' :: tail).take n ≠ ds := by
    intro he
    apply hnl
    rw [← he,List.mem_take_iff_getElem]
    refine ⟨xs.length,?_,?_⟩
    · simp; omega
    · rw [List.getElem_append_right (Nat.le_refl _)]
      simp
  simp only [beq_eq_false_iff_ne.mpr ne,beq_eq_false_iff_ne.mpr ne']

theorem short {xs ds : Chars} {n : Nat} (h : (xs.take n == ds) = true)
    (hn : ds.length = n) : n ≤ xs.length := by
  have he := congrArg List.length (eq_of_beq h)
  rw [List.length_take] at he
  omega


theorem sourceFlush (w : Chars) (ts acc : List String) :
    Source.flush w (ts ++ acc) = (Source.flush w ts).map (· ++ acc) := by
  unfold Source.flush
  cases w.reverse with
  | nil => rfl
  | cons c cs =>
    by_cases h : c.isDigit = true
    · simp only [h,ite_true]
      cases Source.numeral (c::cs) <;> rfl
    · simp only [h]
      rfl

theorem parityFlush (w : Chars) (ts acc : List Parity.Token) :
    Parity.flush w (ts ++ acc) = (Parity.flush w ts).map (· ++ acc) := by
  unfold Parity.flush
  cases w.reverse with
  | nil => rfl
  | cons c cs =>
    by_cases h : c.isDigit = true
    · simp only [h,ite_true]
      cases Parity.numeric (c::cs) <;> rfl
    · simp only [h]
      rfl

theorem lineFlush (w : Chars) (ts acc : List Parity.Token) :
    Parity.finishLine w (ts ++ acc) = Parity.finishLine w ts ++ acc := by
  simp only [Parity.finishLine]
  split <;> rfl

end Midfall.CheckedGenerator.Backend.Lex
