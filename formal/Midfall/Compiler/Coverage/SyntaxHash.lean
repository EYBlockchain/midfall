import Midfall.Compiler.Coverage.SyntaxNumbers

/-! Spelling of an unpadded hexadecimal literal emitted by the PCS renderer. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator Backend

theorem hash {n : Nat} (hn : n < 2^256) : Numeral (hashHex n).toList n := by
  by_cases hi : n < 16
  · interval_cases n <;> exact ⟨by decide +kernel, ⟨'0',_,rfl,rfl⟩,rfl,rfl⟩
  have hh : 2 ≤ (Nat.toDigits 16 n).length := by
    have hx : ¬(Nat.toDigits 16 n).length ≤ 1 := by
      rw [Nat.length_toDigits_le_iff (by decide) (by decide)]
      exact hi
    omega
  have p := padded hn (le_refl 2) (by decide)
  rw [Text.pad_eq,Text.paddedHex,Nat.sub_eq_zero_of_le hh,
    List.replicate_zero,List.nil_append] at p
  split at p
  · rename_i e
    have len := congrArg List.length (eq_of_beq e)
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    omega
  · simp only [hashHex,hexDigits,String.toList_append,String.toList_ofList]
    exact p

#assert_axioms Midfall.CheckedGenerator.Coverage.Syntax.hash [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
