import Midfall.Compiler.Backend.Rows

/-!
Character-list evaluation rules for the generator's number and pointer
formatters. Literal strings are read through String.toList_ofList, so the
kernel checks the quoted characters against the original literal.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Generator

open Lean Meta in
simproc_decl literalChars (String.toList _) := fun e => do
  let .lit (.strVal s) := e.appArg! | return .continue
  let rhs := toExpr s.toList
  return .done {expr := rhs, proof? := some (mkApp (mkConst ``String.toList_ofList) rhs)}

def hex (n : Nat) : Chars :=
  let h := Nat.toDigits 16 n
  if h.length % 2 == 1 then ['0','x','0'] ++ h else ['0','x'] ++ h

theorem hex_eq (n : Nat) : (hexFilter n).toList = hex n := by
  simp only [hexFilter,hexDigits,hex,String.length_ofList]
  split <;> simp only [String.toList_append,String.toList_ofList,literalChars]

def paddedHex (pad n : Nat) : Chars :=
  let h := Nat.toDigits 16 n
  let cs := ['0','x'] ++ (List.replicate (pad - h.length) '0' ++ h)
  if cs == ['0','x','0'] then ['0','x'] ++ List.replicate pad '0' else cs

theorem eqChars (s t : String) : (s == t) = (s.toList == t.toList) := by
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,String.toList_inj]

theorem toList_ite (p : Prop) [Decidable p] (a b : String) :
    (if p then a else b).toList = if p then a.toList else b.toList := by split <;> rfl

theorem pad_eq (pad n : Nat) : (hexPaddedFilter pad n).toList = paddedHex pad n := by
  simp only [hexPaddedFilter,paddedHex,padLeft,hexDigits,toList_ite,eqChars,String.length_ofList,
    String.toList_append,String.toList_ofList,literalChars]

def offset (i : Int) : Chars :=
  hex (if i < 0 then (i + (2 : Int)^64).toNat else i.toNat)

def pointer : Value → Chars
  | .integer i => if i ≥ 0 then offset i else "sub(0, ".toList ++ offset (-i) ++ [')']
  | .identifier name 0 => name.toList
  | .identifier name i =>
    if i > 0 then "add(".toList ++ name.toList ++ ", ".toList ++ offset i ++ [')']
    else "sub(".toList ++ name.toList ++ ", ".toList ++ offset (-i) ++ [')']

theorem pointer_eq (v : Value) : (printPtr v).toList = pointer v := by
  rw [printPtr,printValue.eq_def,pointer.eq_def]
  split <;> simp only [toList_ite,String.toList_append,fmtHex,hex_eq]
  all_goals rw [show ")".toList = [')'] from String.toList_ofList]
  all_goals rfl

theorem decimal_chars (n : Nat) : (toString n).toList = Nat.toDigits 10 n :=
  Nat.toList_repr

theorem jinja_chars {α : Type} (xs : List α) (f : α → JinjaLoop → String) :
    (jinjaFor xs f).toList =
      xs.zipIdx.flatMap (fun p => (f p.1 ⟨p.2,p.2+1,p.2 == 0,p.2+1 == xs.length⟩).toList) := by
  rw [jinjaFor,String.toList_join,List.flatMap_map]

#assert_axioms hex_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms pad_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms pointer_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
