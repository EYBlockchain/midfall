import Midfall.Compiler.Coverage.SyntaxKeyCells

/-! Every word of a generated key is parsed in payload order, including
all four limbs of every fixed and permutation commitment. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Key

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Source.Key (addr store stores close ast)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator (Line)

variable {vk : Halo2VerifyingKey}

def lineCheck (ls : List Line) (ts : Toks) : Bool :=
  match ls.flatMap Text.lineTail ++ ['\n'] with
  | '\n' :: cs => pieceCheck cs ts
  | _ => false

theorem checked {ls : List Line} {ts : Toks} (h : lineCheck ls ts = true) : Lines ls ts := by
  unfold lineCheck at h
  split at h
  · exact ⟨_,by assumption,Syntax.literal h⟩
  · contradiction

def notice : List Line :=
  [ .text (indentAt vkAssemblyLevel ++ "// Header, base-point, and quotient-program words generated from"),
    .text (indentAt vkAssemblyLevel ++ "// VkPayloadLayout. The inline names on each mstore identify the"),
    .text (indentAt vkAssemblyLevel ++ "// exact slot in the rendered source.") ]

def ending : List Line :=
  [ .text "",
    .text (indentAt vkAssemblyLevel ++ "// Return exactly the INVALID prefix plus the generated payload. The"),
    .text (indentAt vkAssemblyLevel ++ "// linked verifier pins this byte length and the resulting codehash.") ]

def start : Body :=
  [ .letDecl ["runtime"] (some (Direct.num 128)),
    .letDecl ["payload"] (some (.builtin .add [.var "runtime",Direct.num 1])),
    .exprStmt (.builtin .mstore8 [.var "runtime",Direct.num 254]) ]

set_option maxRecDepth 32768

theorem leading : Lines vkLeadingCommentLines [] := checked (by decide +kernel)

theorem annotate : Lines notice [] := checked (by decide +kernel)

theorem final_note : Lines ending [] := checked (by decide +kernel)

theorem setup (h : vk.constructorPayloadMptr = 128) :
    Lines (vkSetupLines vk) (body start) := by
  apply checked
  rw [vkSetupLines,h]
  decide +kernel

theorem finish_lines (h : vk.runtimeLen < 2^200) :
    Lines vk.constructorReturnLines (body [close vk.runtimeLen]) := by
  have he : 1 + 32*(vk.constants.length + 4*vk.fixedComms.length + 4*vk.permutationComms.length) =
      vk.runtimeLen := by
    rw [Halo2VerifyingKey.runtimeLen,Halo2VerifyingKey.len,vkRuntimePrefixLen]
    omega
  rw [Halo2VerifyingKey.constructorReturnLines,he,body,body,List.append_nil]
  exact final_note.append (finish (by omega))

theorem stores_append (xs ys : List Word256) (i : Nat) :
    stores (xs ++ ys) i = stores xs i ++ stores ys (i + 32*xs.length) := by
  induction xs generalizing i with
  | nil => simp only [List.nil_append,List.length_nil,Nat.mul_zero,Nat.add_zero,stores]
  | cons x xs ih =>
    rw [List.cons_append,stores,stores,ih,List.cons_append,List.length_cons]
    rw [show i+32+32*xs.length = i + 32*(xs.length+1) by omega]

theorem point_size (ps : List G1Words) : (ps.flatMap pointWords).length = 4*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    change 4 + _ = _
    omega

set_option maxHeartbeats 850000 in
theorem cells_body (h : Comments vk) (bound : vk.runtimeLen < 2^200)
    (ptr : vk.constructorPayloadMptr = 128) :
    Lines vk.constructorLines (body (ast vk)) := by
  have hl := bound
  rw [Halo2VerifyingKey.runtimeLen,Halo2VerifyingKey.len,vkRuntimePrefixLen] at hl
  have a := constants_all h (by omega)
  have b := groups_all fixed_safe (name := "fixed_comms") (by decide +kernel)
    vk.constants.length vk.fixedComms (by omega)
  have c := groups_all perm_safe (name := "permutation_comms") (by decide +kernel)
    (vk.constants.length + 4*vk.fixedComms.length) vk.permutationComms (by omega)
  have u : Lines vk.constructorLines
      (((((([] ++ body start) ++ []) ++ body (stores (vk.constants.map (·.2)) 0)) ++
      body (stores (vk.fixedComms.flatMap pointWords) (32*vk.constants.length))) ++
      body (stores (vk.permutationComms.flatMap pointWords)
        (32*(vk.constants.length + 4*vk.fixedComms.length)))) ++ body [close vk.runtimeLen]) :=
    (((((leading.append (setup ptr)).append annotate).append a).append b).append c).append
      (finish_lines bound)
  have shape : ast vk = start ++ (stores (vk.constants.map (·.2)) 0 ++
      stores (vk.fixedComms.flatMap pointWords) (32*vk.constants.length) ++
      stores (vk.permutationComms.flatMap pointWords) (32*(vk.constants.length + 4*vk.fixedComms.length)))
      ++ [close vk.runtimeLen] := by
    change start ++ (stores ((vk.constants.map (·.2)) ++ vk.fixedComms.flatMap pointWords ++
      vk.permutationComms.flatMap pointWords) 0 ++ [close _]) = _
    rw [stores_append,stores_append,List.length_append,List.length_map,point_size,
      Nat.zero_add,Nat.zero_add,List.append_assoc start]
  rw [shape]
  simp only [List.append_nil,List.nil_append,append_body,List.append_assoc] at u ⊢
  exact u

private theorem format (a b : String) (s : String) (xs : List Line) :
    (a ++ "\n" ++ renderLines (.text s :: xs) ++ b).toList =
    a.toList ++ ((Line.text s :: xs).flatMap Text.lineTail ++ b.toList) := by
  simp only [String.toList_append,renderLines,Text.lineTail_eq,List.flatMap_cons,
    Text.lineTail,renderLine,Text.literalChars,List.append_assoc,List.nil_append,
    List.cons_append]

private theorem format_lines (a b : String) (vk : Halo2VerifyingKey) :
    (a ++ "\n" ++ renderLines vk.constructorLines ++ b).toList =
    a.toList ++ (vk.constructorLines.flatMap Text.lineTail ++ b.toList) := by
  rw [Halo2VerifyingKey.constructorLines,Halo2VerifyingKey.constructorBodyLines,
    vkLeadingCommentLines]
  simp only [List.cons_append,List.nil_append]
  exact format ..

private theorem source_eq (vk : Halo2VerifyingKey) :
    (renderHalo2VerifyingKey vk).toList = Lex.keyLead.val ++
       (vk.constructorLines.flatMap Text.lineTail ++ vkvEpilogue.toList) := by
  exact (format_lines vkvPrologue vkvEpilogue vk).trans
    (congrArg (· ++ (vk.constructorLines.flatMap Text.lineTail ++ vkvEpilogue.toList))
      Lex.keyLead.property)

private def endChars := "        }\n    }\n}".toList

theorem source (h : Comments vk) (bound : vk.runtimeLen < 2^200)
    (ptr : vk.constructorPayloadMptr = 128) :
    Lex.Prefix (renderHalo2VerifyingKey vk).toList (Grammar.key (ast vk)) := by
  obtain ⟨cs,he,p⟩ := cells_body h bound ptr
  have ep : vkvEpilogue.toList = ['\n'] ++ endChars := rfl
  have close : Piece endChars ["}","}","}"] := Syntax.literal (by decide +kernel)
  rw [source_eq,ep,←List.append_assoc _ ['\n'],he,List.cons_append,Lex.opening]
  exact Lex.key_start.join (p.append close).segment

#assert_axioms leading [propext, Classical.choice, Quot.sound] native []
#assert_axioms annotate [propext, Classical.choice, Quot.sound] native []
#assert_axioms final_note [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_lines [propext, Classical.choice, Quot.sound] native []
#assert_axioms stores_append [propext, Quot.sound] native []
#assert_axioms point_size [propext, Quot.sound] native []
#assert_axioms cells_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms source [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Key
