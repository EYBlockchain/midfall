import Midfall.Compiler.Coverage.Flow.PcsSpelling
import Midfall.Compiler.Coverage.SyntaxUpper

/-! Safety and injectivity of numbered PCS local variables. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsText

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Syntax.Constants (series series_front series_injective)
open Syntax.Typing (Name atom)

def stems : List String :=
  ["q_eval_set_","rot_pt_","dx_","dx_inv_","lbasis_","lbasis_inv_","bp_","term_",
   "x4_pow_","lin_cur_scalar_","lin_query_scalar_","q_com_lin_cur_scalar_",
   "q_com_lin_query_scalar_","q_com_trace_ok_"]

def stem (x : String) := String.ofList ((x.toList.reverse.dropWhile Char.isDigit).reverse)

private theorem decimal_letter (i : Nat) (c : Char) (hc : c ∈ (toString i).toList) :
    (c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '_')) ∧ c.isDigit = true := by
  rw [Text.decimal_chars] at hc
  let p := fun c : Char => decide ((c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '_')) ∧
    c.isDigit = true)
  have hd (d : Nat) (hlt : d < 10) : p d.digitChar = true := by
    interval_cases d <;> decide
  exact of_decide_eq_true (ConstText.toDigits_chars (by decide) p hd i c hc)

private theorem properties : ∀ x ∈ stems,
    Scope.Grammar.Word x ∧ stem x = x ∧ '_' ∈ x.toList ∧ lower x = true := by decide +kernel

private theorem operators {x : String} (h : '_' ∈ x.toList) : YulSemantics.EVM.parse x = none := by
  unfold YulSemantics.EVM.parse
  split
  all_goals first | rfl | exfalso; revert h; decide +kernel

theorem stem_eq (h : s ∈ stems) (i : Nat) : stem (s ++ toString i) = s := by
  unfold stem
  rw [String.toList_append,List.reverse_append,List.dropWhile_append_of_pos
    (p := Char.isDigit) (fun c hc => (decimal_letter i c (List.mem_reverse.mp hc)).2)]
  exact (properties s h).2.1

theorem inj (h : s ∈ stems) (g : t ∈ stems) :
    s ++ toString i = t ++ toString j ↔ s = t ∧ i = j := by
  refine ⟨fun he => ?_, fun ⟨e,f⟩ => e ▸ f ▸ rfl⟩
  have hs := congrArg stem he
  rw [stem_eq h,stem_eq g] at hs
  subst t
  exact ⟨rfl, series_injective s he⟩

theorem named (h : s ∈ stems) (i : Nat) : Scope.Grammar.Word (s ++ toString i) := by
  have w := (properties s h).1
  refine ⟨?_,(series_front w i) ▸ ?_,?_⟩
  · exact fun he => w.1 (String.append_eq_empty_iff.mp he).1
  · exact w.2.1
  · intro c hc
    rw [String.toList_append] at hc
    exact (List.mem_append.mp hc).elim (w.2.2 _) fun he => (decimal_letter _ _ he).1

theorem suffix (x : String) (h : x ∈ stems) (i : Nat) :
    Span (x ++ toString i) [x ++ toString i] := identifier (named h i)

private theorem reserved : ∀ x ∈ Scope.forbidden, stem x ∉ stems := by decide +kernel

private theorem keywords : ∀ x ∈
    ["let","if","for","switch","case","default","function","break","continue","leave",
     "true","false"], x ∈ Scope.forbidden := by decide +kernel

theorem suffix_name (h : s ∈ stems) (i : Nat) : Name (s ++ toString i) := by
  have w := named h i
  have nf : s ++ toString i ∉ Scope.forbidden :=
    fun he => reserved _ he (by rw [stem_eq h]; exact h)
  have hu : '_' ∈ (s ++ toString i).toList := by
    rw [String.toList_append]
    exact List.mem_append_left _ (properties s h).2.2.1
  refine ⟨?_,w.2.2,nf,operators hu⟩
  rw [Text.identTok]
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  refine ⟨⟨⟨Bool.eq_false_iff.mpr (fun e => w.1 (String.isEmpty_iff.mp e)),w.2.1⟩,
    fun c hc => .inl (.inl (w.2.2 _ hc).2)⟩,?_⟩
  exact Bool.eq_false_iff.mpr fun he => nf (keywords _ (List.contains_iff_mem.mp he))

theorem suffix_atom (h : s ∈ stems) (i : Nat) : atom (s ++ toString i) = true := by
  have hl := (properties s h).2.2.2
  have he : s.toList ≠ [] := by intro he; rw [lower,he] at hl; contradiction
  obtain ⟨c,cs,hc⟩ := List.exists_cons_of_ne_nil he
  simp only [atom,lower,String.toList_append,hc,List.cons_append,List.head?_cons] at hl ⊢
  simp only [hl,Bool.true_or]

#assert_axioms suffix_name [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix_atom [propext, Classical.choice, Quot.sound] native []
#assert_axioms inj [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
