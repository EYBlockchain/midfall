import Midfall.Compiler.Coverage.SyntaxColumns

/-! Header constants are upper-case words. Such words cannot bind Yul
builtins. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Constants
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

open Decider
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem builtin {x : String} (u : x.front.isUpper = true) :
    YulSemantics.EVM.parse x = none := by
  unfold YulSemantics.EVM.parse
  split
  all_goals first | rfl | exact (Bool.false_ne_true u).elim

#assert_axioms builtin [propext, Classical.choice, Quot.sound] native []
def reserved : List String :=
  ["AUTHORIZED_VK","EXPECTED_VK_CODEHASH","BUILD_ID","AUTHORIZED_QUOTIENT",
   "EXPECTED_QUOTIENT_CODEHASH"]

def Upper (x : String) : Prop :=
  x.front.isUpper = true ∧ ∀ c ∈ x.toList, c.isLower = false

def Capital (x : String) : Prop := Scope.Grammar.Word x ∧ Upper x ∧ x ∉ reserved

instance (x : String) : Decidable (Upper x) := by unfold Upper; infer_instance
instance (x : String) : Decidable (Capital x) := by unfold Capital; infer_instance

private theorem restricted : ∀ x ∈ Scope.forbidden, Upper x → x ∈ reserved :=
  by decide +kernel

private theorem reservedWords : ∀ x ∈
    ["let","if","for","switch","case","default","function","break","continue","leave",
     "true","false"], x ∈ Scope.forbidden := by decide +kernel

theorem Capital.safe {x : String} (h : Capital x) : SafeName x := by
  obtain ⟨w,u,r⟩ := h
  have nf : x ∉ Scope.forbidden := fun he => r (restricted _ he u)
  refine ⟨?_,w.2.2,nf,builtin u.1⟩
  rw [Text.ident_eq,Text.identTok]
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  refine ⟨⟨⟨Bool.eq_false_iff.mpr (fun e => w.1 (String.isEmpty_iff.mp e)),w.2.1⟩,
    fun c hc => .inl (.inl (w.2.2 _ hc).2)⟩,?_⟩
  exact Bool.eq_false_iff.mpr fun he => nf (reservedWords x (List.contains_iff_mem.mp he))

theorem Capital.constant {x : String} {n : Nat} (h : Capital x) (hn : n < 2^256) :
    Constant (x,n) :=
  ⟨h.safe,h.2.1.1,h.2.1.2,hn⟩

def Distinct (x : String) (xs : List String) : Prop :=
  ∀ y ∈ xs, x.toList.isPrefixOf y.toList = false

instance (x : String) (xs : List String) : Decidable (Distinct x xs) :=
  by unfold Distinct; infer_instance

def series (x : String) (i : Nat) := x ++ toString i

theorem Distinct.excludes {x : String} {xs : List String} (h : Distinct x xs)
    {y : String} (hy : y ∈ xs) (i : Nat) : series x i ≠ y := by
  rintro rfl
  have g := h _ hy
  have t : x.toList.isPrefixOf (series x i).toList = true := by
    rw [series,String.toList_append]
    exact List.isPrefixOf_iff_prefix.mpr ⟨_,rfl⟩
  exact Bool.false_ne_true (g.symm.trans t)

theorem series_front {x : String} (h : Scope.Grammar.Word x) (i : Nat) :
    (series x i).front = x.front := by
  have hn : x.toList ≠ [] := fun he =>
    h.1 (String.toList_inj.mp (he.trans String.toList_empty.symm))
  obtain ⟨a,xs,hx⟩ := List.exists_cons_of_ne_nil hn
  simp only [series,String.front_eq,String.front?_eq,String.toList_append,hx,
    List.head?_cons,List.cons_append]

private theorem decimal_letter (i : Nat) (c : Char) (hc : c ∈ (toString i).toList) :
    (c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '_')) ∧ c.isLower = false := by
  rw [Text.decimal_chars] at hc
  let p := fun c : Char => decide ((c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '_')) ∧
    c.isLower = false)
  have hd (d : Nat) (hlt : d < 10) : p d.digitChar = true := by
    interval_cases d <;> decide
  exact of_decide_eq_true (ConstText.toDigits_chars (by decide) p hd i c hc)

theorem Capital.series_name {x : String} (h : Capital x) (d : Distinct x reserved) (i : Nat) :
    Capital (series x i) := by
  obtain ⟨w,u,_⟩ := h
  refine ⟨⟨?_,by rw [series_front w,w.2.1],?_⟩,⟨by rw [series_front w,u.1],?_⟩,
     fun hm => d.excludes hm i rfl⟩
  · intro e
    exact w.1 (String.append_eq_empty_iff.mp e).1
  · intro c hc
    rw [series,String.toList_append] at hc
    exact (List.mem_append.mp hc).elim (w.2.2 _) fun he => (decimal_letter _ _ he).1
  · intro c hc
    rw [series,String.toList_append] at hc
    exact (List.mem_append.mp hc).elim (u.2 _) fun he => (decimal_letter _ _ he).2

theorem series_injective (x : String) : Function.Injective (series x) := by
  intro i j h
  have g := congrArg String.toList h
  rw [series,series,String.toList_append,String.toList_append] at g
  have e := congrArg String.toNat? (String.toList_inj.mp (List.append_cancel_left g))
  simpa only [Parse.decimal_option,Option.some.injEq] using e

#assert_axioms Capital.constant [propext, Classical.choice, Quot.sound] native []
#assert_axioms Capital.series_name [propext, Classical.choice, Quot.sound] native []
#assert_axioms series_injective [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Constants
