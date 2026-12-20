import Midfall.Compiler.Backend.Text
import Midfall.Compiler.DirectSyntax

/-!
Represent each emitted Direct line as the concatenation of its parts.
Kernel evaluation can then read the actual source characters without
decoding a growing UTF-8 array at every character.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Assumptions Midfall.Generator Midfall.Lowering Midfall.LoweringV2


def expr : Direct.Tree → List Char
  | .lit w => Nat.toDigits 10 w.toNat
  | .load p => "mload(".toList ++ Nat.toDigits 10 p ++ ")".toList
  | .plus x y =>
    "addmod(".toList ++ expr x ++ ", ".toList ++ expr y ++ ", ".toList ++ Nat.toDigits 10 r ++ ")".toList
  | .times x y =>
    "mulmod(".toList ++ expr x ++ ", ".toList ++ expr y ++ ", ".toList ++ Nat.toDigits 10 r ++ ")".toList
  | .neg x =>
    "addmod(0, sub(".toList ++ Nat.toDigits 10 r ++ ", ".toList ++ expr x ++ "), ".toList ++
      Nat.toDigits 10 r ++ ")".toList

def store (w : Direct.Write) : List Char :=
  "mstore(".toList ++ Nat.toDigits 10 w.dst ++ ", ".toList ++ expr w.rhs ++ ")".toList

theorem expr_eq (e : Direct.Tree) : e.text.toList = expr e := by
  induction e <;>
    simp only [expr,Direct.Tree.text,toString,Nat.toList_repr,String.toList_append, *]

theorem store_eq (w : Direct.Write) : w.text.toList = store w := by
  simp only [store,Direct.Write.text,toString,Nat.toList_repr,String.toList_append,expr_eq]

def margin (lines : List (List Char)) : List Char :=
  lines.flatMap fun s => "\n            ".toList ++ s

theorem indent_eq (lines : List String) :
    (Direct.indent lines).toList = margin (lines.map String.toList) := by
  have proj : (List.zipIdx lines).map Prod.fst = lines := List.zipIdx_map_fst 0 _
  unfold Direct.indent jinjaFor
  conv => rhs; rw [← proj]
  simp only [String.toList_join,margin,List.flatMap_map,List.map_map,
    Function.comp_def,String.toList_append]

theorem rendered (b : Direct.Build) :
    (Direct.blockText b).toList = margin
      (["{".toList] ++ (Direct.gatePrefix b.layout b.gs b.yp).map store ++
        b.families.lines.map String.toList ++ [store (Direct.finalWrite b.layout b.dest), "}".toList]) := by
  rw [Direct.blockText_eq, indent_eq]
  simp only [Direct.Build.render, Direct.renderBlocks, List.map_append, List.map_map,
    Function.comp_def, List.map_cons, List.map_nil, store_eq]

theorem families (b : Direct.Build) :
    (Direct.familiesText b).toList =
      margin (["{".toList] ++ b.families.lines.map String.toList ++ ["}".toList]) := by
  rw [Direct.familiesText, indent_eq]
  simp only [List.map_append, List.map_cons, List.map_nil]

noncomputable def blockChars (cs : List Char) :=
  (scanned.val cs false [] []).bind parser.val

theorem source_chars (s : String) : Source.block s = blockChars s.toList := by
  rw [block_eq]
  rfl

noncomputable def direct (b : Direct.Build) : {o : Option Source.Body // Direct.parse b = o} :=
  ⟨_,by
    rw [Direct.parse, source_chars, source_chars, families, rendered]⟩

#assert_axioms rendered [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
