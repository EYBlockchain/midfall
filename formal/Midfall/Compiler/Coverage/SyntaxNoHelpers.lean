import Midfall.Compiler.DirectRender
import Midfall.Generator.ConstText

/-! Literal expression stores cannot trigger helper recognition. The
character 'q' never occurs in their operator names or arguments. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator
open Direct (Tree Write)

private theorem nat_no_q (n : Nat) : 'q' ∉ (toString n).toList :=
  fun h => (by decide : ¬('q'.isDigit = true)) (ConstText.toString_chars n _ h)

private theorem string_text (x : String) : toString x = x := rfl

theorem tree_no_q (t : Tree) : 'q' ∉ t.text.toList := by
  induction t <;> simp only [Tree.text,String.toList_append,List.mem_append,not_or]
  all_goals simp only [nat_no_q,string_text, *]
  all_goals decide +kernel

theorem write_no_q (w : Write) : 'q' ∉ w.text.toList := by
  simp only [Write.text,String.toList_append,List.mem_append,not_or]
  simp only [tree_no_q,nat_no_q,string_text]
  decide +kernel

theorem no_marker (w : Write) (s : String) (h : 'q' ∈ s.toList) :
    w.text.contains s = false := by
  rw [String.contains_string_eq_false_iff]
  exact fun hi => write_no_q w (hi.subset h)

theorem no_helpers (w : Write) : w.text.contains "q_pow5(" = false ∧
    w.text.contains "q_limb7(" = false ∧ w.text.contains "q_limb7_wide(" = false :=
  ⟨no_marker _ _ (by decide +kernel), no_marker _ _ (by decide +kernel),
    no_marker _ _ (by decide +kernel)⟩

#assert_axioms tree_no_q [propext, Classical.choice, Quot.sound] native []
#assert_axioms write_no_q [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_marker [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_helpers [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
