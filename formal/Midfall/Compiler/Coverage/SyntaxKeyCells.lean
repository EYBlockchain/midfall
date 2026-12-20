import Midfall.Compiler.Coverage.SyntaxKeyLines

/-! Structural translation of the ordered constant and commitment regions.
The proof is independent of the number of words and the point values. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Key

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Source.Key (addr store stores close ast)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator (Line)

def cells (vk : Halo2VerifyingKey) (i : Nat) (xs : List (String × Word256)) : List Line :=
  ((List.range' i xs.length).zip xs).flatMap fun (k, (_,v)) =>
    ((vk.wordHeaders k).map fun h => .text (indentAt vkAssemblyLevel ++ "// " ++ h))
      ++ [vkPayloadWordLine k v (vk.wordComment k)]

structure Comments (vk : Halo2VerifyingKey) : Prop where
  note : ∀ i < vk.constants.length, Comment (vk.wordComment i).toList
  before : ∀ i < vk.constants.length, ∀ s ∈ vk.wordHeaders i, Comment s.toList

variable {vk : Halo2VerifyingKey}

theorem constants (h : Comments vk) (len : 32*vk.constants.length < 2^256)
    (i : Nat) (xs : List (String × Word256)) (hi : i+xs.length ≤ vk.constants.length) :
    Lines (cells vk i xs) (body (stores (xs.map (·.2)) (32*i))) := by
  induction xs generalizing i with
  | nil => exact .empty
  | cons x xs ih =>
    obtain ⟨s,v⟩ := x
    rw [List.length_cons] at hi
    have hl : i < vk.constants.length := by omega
    have hc := comments (h.before i hl)
    have ha := payload v (i := i) (by omega) (h.note i hl)
    have ht := ih (i+1) (by omega)
    rw [Nat.mul_add,Nat.mul_one] at ht
    rw [List.map_cons,stores,body]
    exact (hc.append ha).append ht

theorem constants_all (h : Comments vk) (len : 32*vk.constants.length < 2^256) :
    Lines (vkConstantLines vk) (body (stores (vk.constants.map (·.2)) 0)) := by
  rw [vkConstantLines,List.range_eq_range']
  exact constants h len 0 _ (by omega)

def pointWords (w : G1Words) : List Word256 := [w.xHi,w.xLo,w.yHi,w.yLo]

def groupCells (header : List String) (label : String) (base j : Nat)
    (comms : List G1Words) : List Line :=
  ((List.range' j comms.length).zip comms).flatMap fun (i, w) =>
    (header.map fun h =>
      .text (indentAt vkAssemblyLevel ++ "// " ++ h.replace "IDX" (toString i)))
    ++ [ vkPayloadWordLine (base + 4*i) w.xHi (label ++ "[" ++ toString i ++ "].x_hi"),
         vkPayloadWordLine (base + 4*i+1) w.xLo (label ++ "[" ++ toString i ++ "].x_lo"),
         vkPayloadWordLine (base + 4*i+2) w.yHi (label ++ "[" ++ toString i ++ "].y_hi"),
         vkPayloadWordLine (base + 4*i+3) w.yLo (label ++ "[" ++ toString i ++ "].y_lo") ]

def HeaderSafe (header : List String) : Prop :=
  ∀ s ∈ header, ∀ i : Nat, Comment (s.replace "IDX" (toString i)).toList

private theorem label {s t : String} (hs : Comment s.toList) (ht : Comment t.toList)
    (i : Nat) : Comment (s ++ "[" ++ toString i ++ t).toList := by
  simp only [String.toList_append]
  exact ((hs.append (by decide +kernel)).append (.decimal i)).append ht

variable {header : List String} {name : String}

theorem groups (h : HeaderSafe header) (hn : Comment name.toList)
    (base i : Nat) (ps : List G1Words) (hi : 32*(base + 4*i + 4*ps.length) < 2^256) :
    Lines (groupCells header name base i ps)
      (body (stores (ps.flatMap pointWords) (32*(base+4*i)))) := by
  induction ps generalizing i with
  | nil => exact .empty
  | cons w ps ih =>
    rw [List.length_cons] at hi
    have hc : Lines (header.map fun s =>
        .text (indentAt vkAssemblyLevel ++ "// " ++ s.replace "IDX" (toString i))) [] := by
      have hh (s : String) (hs : s ∈ header) := h s hs i
      have e : ∀ x ∈ header.map (fun s => s.replace "IDX" (toString i)), Comment x.toList := by
        intro x hx
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
        exact hh s hs
      simpa only [List.map_map,Function.comp_def] using comments e
    have a := payload w.xHi (i := base + 4*i) (by omega)
      (label hn (t := "].x_hi") (by decide +kernel) i)
    have b := payload w.xLo (i := base + 4*i + 1) (by omega)
      (label hn (t := "].x_lo") (by decide +kernel) i)
    have c := payload w.yHi (i := base + 4*i + 2) (by omega)
      (label hn (t := "].y_hi") (by decide +kernel) i)
    have d := payload w.yLo (i := base + 4*i + 3) (by omega)
      (label hn (t := "].y_lo") (by decide +kernel) i)
    have tail := ih (i+1) (by omega)
    rw [show 32*(base+4*(i+1)) = 32*(base+4*i)+32+32+32+32 by omega] at tail
    rw [show 32*(base+4*i+1) = 32*(base+4*i)+32 by omega] at b
    rw [show 32*(base+4*i+2) = 32*(base+4*i)+32+32 by omega] at c
    rw [show 32*(base+4*i+3) = 32*(base+4*i)+32+32+32 by omega] at d
    simp only [List.flatMap_cons,pointWords,List.cons_append,List.nil_append,stores,body]
    rw [groupCells,List.length_cons,List.range'_succ,List.zip_cons_cons,List.flatMap_cons]
    dsimp only
    rw [List.append_assoc]
    exact hc.append (a.append (b.append (c.append (d.append tail))))

theorem groups_all (h : HeaderSafe header) (hn : Comment name.toList)
    (base : Nat) (ps : List G1Words) (hi : 32*(base + 4*ps.length) < 2^256) :
    Lines (vkCommLines header name base ps)
      (body (stores (ps.flatMap pointWords) (32*base))) := by
  rw [vkCommLines,List.range_eq_range']
  exact groups h hn base 0 ps hi

def fixedStrings :=
  ["Fixed-column commitment IDX, stored as one","EIP-2537 padded uncompressed G1 slot."]

def permStrings :=
  ["Permutation commitment IDX, also a 4-word","EIP-2537 padded uncompressed G1 slot."]

set_option maxRecDepth 4096 in
theorem fixed_safe : HeaderSafe fixedStrings := by
  intro s hs i
  simp only [fixedStrings,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl <;> rw [Text.index_sub]
  · change Comment ("Fixed-column commitment ".toList ++
      (Nat.toDigits 10 i ++ ", stored as one".toList))
    rw [← Text.decimal_chars]
    exact Comment.append (by decide +kernel) ((Comment.decimal i).append (by decide +kernel))
  · change Comment "EIP-2537 padded uncompressed G1 slot.".toList
    decide +kernel

set_option maxRecDepth 4096 in
theorem perm_safe : HeaderSafe permStrings := by
  intro s hs i
  simp only [permStrings,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl <;> rw [Text.index_sub]
  · change Comment ("Permutation commitment ".toList ++
      (Nat.toDigits 10 i ++ ", also a 4-word".toList))
    rw [← Text.decimal_chars]
    exact Comment.append (by decide +kernel) ((Comment.decimal i).append (by decide +kernel))
  · change Comment "EIP-2537 padded uncompressed G1 slot.".toList
    decide +kernel

#assert_axioms constants_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms groups_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms perm_safe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Key
