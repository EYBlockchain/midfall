import Midfall.Compiler.Scope.Lexical
import Midfall.Compiler.Parity.Check

/-!
Validate the complete pair. Neither checker accepts a substring,
a supplied tree or a detached constant map. The parsing inputs and the
trees compared with the independent grammar are the very source bytes
used by the operational semantics.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

abbrev Files := Bytes × Bytes

def verifierCheck (src : Bytes) : Bool :=
  match Source.verifier src,Parity.lex src with
  | some v,some ts =>
    Source.wellScoped v &&
    decide (Grammar.Stream ts ∧ Grammar.HeaderOK v.head ts) &&
    Parity.project ts == Grammar.verifier v
  | _,_ => false

def keyCheck (src : Bytes) : Bool :=
  match Source.key src,Parity.lex src with
  | some b,some ts =>
    checkRegion [] [] b b && decide (Grammar.Stream ts) &&
    Parity.project ts == Grammar.key b
  | _,_ => false

def check (files : Files) : Bool := verifierCheck files.1 && keyCheck files.2

structure Valid (v : Verifier) : Prop where
  recognized : Source.wellScoped v = true
  table : Constants v.head.constants
  probe : Inlined v.head.constants [] v.probe
  first : Inlined v.head.constants [] v.first
  second : Inlined v.head.constants ["vk"] v.second

structure Checked (files : Files) : Prop where
  verifier : ∃ v ts, Source.verifier files.1 = some v ∧
    Grammar.Spelled files.1 (Grammar.verifier v) ts ∧
    Grammar.HeaderOK v.head ts ∧ Valid v
  key : ∃ k ts, Source.key files.2 = some k ∧
    Grammar.Spelled files.2 (Grammar.key k) ts ∧
    checkRegion [] [] k k = true ∧ Resolved [] [] k k

variable {v : Verifier} {k : Body} {files other : Files}

theorem valid (h : Source.wellScoped v = true) : Valid v := by
  have hs := h
  simp only [Source.wellScoped,Bool.and_eq_true] at hs
  have hp := clean_sound hs.1.1.1.2
  exact ⟨h,hp.table,hp,clean_sound hs.1.1.2,main_sound hs.1.2⟩

theorem sound (h : check files = true) : Checked files := by
  rw [check,Bool.and_eq_true] at h
  obtain ⟨hv,hk⟩ := h
  constructor
  · unfold verifierCheck at hv
    split at hv
    · rename_i v ts hp ht
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
      exact ⟨v,ts,hp,⟨Parity.lex_iff.mp ht,hv.1.2.1,hv.2⟩,hv.1.2.2,valid hv.1.1⟩
    · contradiction
  · unfold keyCheck at hk
    split at hk
    · rename_i k ts hp ht
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hk
      exact ⟨k,ts,hp,⟨Parity.lex_iff.mp ht,hk.1.2,hk.2⟩,hk.1.1,checkRegion_sound hk.1.1⟩
    · contradiction

theorem check_iff : check files = true ↔ Checked files := by
  refine ⟨sound,?_⟩
  rintro ⟨⟨v,ts,hv,hs,hhead,hok⟩,⟨k,ks,hk,ht,hb,_⟩⟩
  simp only [check,verifierCheck,keyCheck,hv,hk,Parity.lex_iff.mpr hs.scanned,
    Parity.lex_iff.mpr ht.scanned,hok.recognized,hb,hs.exact,ht.exact,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨True.intro,hs.stream,hhead⟩,True.intro⟩,⟨⟨True.intro,ht.stream⟩,True.intro⟩⟩

theorem Checked.valid (h : Checked files) (hv : Source.verifier files.1 = some v) : Valid v := by
  obtain ⟨_,_,he,_,_,hok⟩ := h.verifier
  cases Option.some.inj (he.symm.trans hv)
  exact hok

theorem Checked.bound (h : Checked files) (hk : Source.key files.2 = some k) :
    Resolved [] [] k k := by
  obtain ⟨_,_,he,_,_,hok⟩ := h.key
  cases Option.some.inj (he.symm.trans hk)
  exact hok

theorem same_check (same : Parity.SameFiles files other) : check files = check other := by
  obtain ⟨_,hvl,hvr⟩ := same.verifier.tokens
  obtain ⟨_,hkl,hkr⟩ := same.key.tokens
  unfold check verifierCheck keyCheck
  rw [same.verifier.parsed,same.key.parsed,Parity.lex_iff.mpr hvl,Parity.lex_iff.mpr hvr,
    Parity.lex_iff.mpr hkl,Parity.lex_iff.mpr hkr]

theorem Checked.transfer (h : Checked files) (same : Parity.SameFiles files other) :
    Checked other := check_iff.mp ((same_check same).symm.trans (check_iff.mpr h))

#assert_axioms valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.valid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.transfer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

