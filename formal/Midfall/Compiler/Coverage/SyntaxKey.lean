import Midfall.Compiler.Coverage.SyntaxKeyScope
import Midfall.Compiler.Coverage.VkTable
import Midfall.Compiler.Coverage.VkDirect
import Midfall.Compiler.Pool

/-! Instantiate the checked constructor theorem on the actual QVM and
Direct tables. No prevalidated syntax or checker success is required. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Key

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Source.Key (addr store stores close ast)
open Backend.Lex (Chars)
open YulSemantics.EVM


private theorem nth {α : Type} {xs : List α} {x : α} {i : Nat} (h : listNth xs i = some x) :
    x ∈ xs := by
  induction xs generalizing i with
  | nil => cases i <;> contradiction
  | cons a xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih h)

def Named (xs : Vk.Constants) : Prop := ∀ p ∈ xs, Comment p.1.toList

variable {vk : Halo2VerifyingKey}

theorem named_append {xs ys : Vk.Constants} (hx : Named xs) (hy : Named ys) :
    Named (xs ++ ys) := fun p hp => (List.mem_append.mp hp).elim (hx p) (hy p)

theorem of_named (h : Named vk.constants)
    (hl : ∀ l ∈ vk.quotientConstLabels, Comment l.toList)
    (hh : ∀ x ∈ vk.quotientConstHeaders, ∀ l ∈ x.2, Comment l.toList) :
    Comments vk := by
  constructor
  · intro i hi
    have good : Comment (vk.constants.getD i ("",0)).1.toList := by
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact h _ (List.getElem_mem hi)
    rw [Halo2VerifyingKey.wordComment]
    split
    · exact good
    · split
      · exact good
      · split
        · exact hl _ (nth (by assumption))
        · exact good
  · intro i _ s hs
    rw [Halo2VerifyingKey.wordHeaders] at hs
    split at hs
    · contradiction
    · split at hs
      · contradiction
      · split at hs
        · rename_i lines he
          obtain ⟨⟨j,ss⟩,hj,hj'⟩ := List.mem_filterMap.mp (nth he)
          dsimp only at hj'
          split at hj'
          · cases hj'
            exact hh _ hj _ hs
          · contradiction
        · contradiction

private theorem named_zip (xs : List String) (ns : List Word256)
    (h : ∀ x ∈ xs, Comment x.toList) : Named (xs.zip ns) := by
  rintro ⟨x,w⟩ hp
  exact h _ (List.of_mem_zip hp).1

set_option maxRecDepth 4096 in
theorem header (i : Vk.Inputs) : Named (Vk.header i) := by
  rw [Vk.header,Vk.constants]
  apply named_append _ (named_zip _ _ (by decide +kernel))
  apply named_append _ (named_zip _ _ (by decide +kernel))
  apply named_append _ (named_zip _ _ (by decide +kernel))
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only <;> decide +kernel

theorem padded_named {s : String} (h : Comment s.toList) (n : Nat) (xs : List Word256) :
    Named (Vk.padded s n xs) := by
  intro p hp
  simp only [Vk.padded,List.mem_append,List.mem_map,List.mem_replicate] at hp
  rcases hp with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ <;> exact h

theorem qvm_names (i : Vk.Inputs) (n : Vk.Counts) (b : VkQuotientBuild) :
    Comments (Vk.qvm i n b) := by
  refine of_named ?_ (by simp [Vk.qvm,Vk.written,Vk.base]) (by simp [Vk.qvm,Vk.written,Vk.base])
  exact named_append (named_append (header i)
    (padded_named (s := "quotient_const") (by decide +kernel) _ _))
    (padded_named (s := "quotient_program") (by decide +kernel) _ _)

private theorem entry_names (gs : Direct.Gates) :
    ∀ p ∈ Direct.table gs, Comment p.label.toList ∧ ∀ s ∈ p.headers, Comment s.toList := by
  intro p hp
  obtain ⟨⟨x,i⟩,_,rfl⟩ := List.mem_map.mp hp
  constructor
  · change Comment ("QC_" ++ toString i ++ " = " ++ toString x.val).toList
    simp only [String.toList_append]
    exact ((Comment.append (by decide +kernel) (.decimal i)).append
      (by decide +kernel)).append (.decimal _)
  · simp only [Direct.entry]
    split
    · decide +kernel
    · simp

theorem direct_names (i : Vk.Inputs) (gs : Direct.Gates) :
    Comments (Vk.direct i (Direct.table gs)) := by
  refine of_named (named_append (header i) ?_) ?_ ?_
  · intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact (by decide +kernel : Comment "quotient_const".toList)
  · intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    exact (entry_names _ p hp).1
  · intro p hp
    obtain ⟨⟨w,j⟩,hw,e⟩ := List.mem_filterMap.mp hp
    dsimp only at e
    split at e
    · contradiction
    · cases e
      exact (entry_names _ w (List.fst_mem_of_mem_zipIdx hw)).2

theorem qvm {i : Vk.Inputs} {n : Vk.Counts} {b : VkQuotientBuild}
    (bound : (Vk.qvm i n b).runtimeLen < 2^200) :
    Parsed (Vk.qvm i n b) (renderHalo2VerifyingKey (Vk.qvm i n b)).toUTF8 :=
  parse (qvm_names i n b) bound rfl

theorem direct {i : Vk.Inputs} {gs : Direct.Gates}
    (bound : (Vk.direct i (Direct.table gs)).runtimeLen < 2^200) :
    Parsed (Vk.direct i (Direct.table gs))
      (renderHalo2VerifyingKey (Vk.direct i (Direct.table gs))).toUTF8 :=
  parse (direct_names i gs) bound rfl

#assert_axioms of_named [propext, Classical.choice, Quot.sound] native []
#assert_axioms qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Key
