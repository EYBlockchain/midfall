import Midfall.Compiler.Parity.Lexer
import Midfall.Compiler.Parity.Syntax
import Midfall.Compiler.SourceLink

/-!
Check source parity role by role. A shared lossless token stream
preserves all original spellings. Separately reparse both entire
files and compare every original declaration and Yul subtree. The
scope checks run on accepted source trees only after comparison.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parity

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Header Verifier)


abbrev Files := ByteArray × ByteArray

def SameTokens (x y : ByteArray) : Prop :=
  ∃ ts, Scanned x ts ∧ Scanned y ts

structure SameFile {α : Type} (parse : ByteArray → Option α) (valid : α → Bool)
    (x y : ByteArray) : Prop where
  tokens : SameTokens x y
  tree : ∃ a, parse x = some a ∧ parse y = some a ∧ valid a = true

structure SameFiles (L F : Files) : Prop where
  verifier : SameFile Source.verifier Source.wellScoped L.1 F.1
  key : SameFile Source.key (Source.clean []) L.2 F.2

def sameTokens (x y : ByteArray) : Bool :=
  match lex x,lex y with
  | some a,some b => a == b
  | _,_ => false

def sameFile {α : Type} (parse : ByteArray → Option α) (valid : α → Bool)
    (eq : α → α → Bool) (x y : ByteArray) : Bool :=
  sameTokens x y &&
  match parse x,parse y with
  | some a,some b => eq a b && valid a && valid b
  | _,_ => false

def check (L F : Files) : Bool :=
  sameFile Source.verifier Source.wellScoped verifierEq L.1 F.1 &&
  sameFile Source.key (Source.clean []) YulSemantics.SyntaxEq.stmtsBeq L.2 F.2

variable {x y z : ByteArray} {L F R : Files} {α : Type} {parse : ByteArray → Option α}
  {valid : α → Bool}

theorem sameTokens_iff : sameTokens x y = true ↔ SameTokens x y := by
  unfold sameTokens
  constructor
  · intro h
    split at h
    · rename_i a b ha hb
      have he : a = b := eq_of_beq h
      subst b
      exact ⟨a,lex_iff.mp ha,lex_iff.mp hb⟩
    · cases h
  · rintro ⟨a,ha,hb⟩
    simp [lex_iff.mpr ha,lex_iff.mpr hb]

theorem sameFile_iff {eq : α → α → Bool} (he : ∀ x y, eq x y = true ↔ x = y) :
    sameFile parse valid eq x y = true ↔ SameFile parse valid x y := by
  rw [sameFile,Bool.and_eq_true,sameTokens_iff]
  constructor
  · rintro ⟨h,k⟩
    split at k
    · rename_i a b ha hb
      obtain ⟨⟨heq,h₁⟩,_⟩ := (show (eq a b = true ∧ valid a = true) ∧ valid b = true by
        simpa only [Bool.and_eq_true] using k)
      have hab := (he _ _).mp heq
      subst b
      exact ⟨h,a,ha,hb,h₁⟩
    · cases k
  · rintro ⟨h,a,ha,hb,h₁⟩
    exact ⟨h,by simp [ha,hb,he,h₁]⟩

theorem check_iff {L F : Files} : check L F = true ↔ SameFiles L F := by
  rw [check,Bool.and_eq_true,sameFile_iff verifier_iff,sameFile_iff body_iff]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.verifier,h.key⟩⟩

theorem SameFile.parsed (h : SameFile parse valid x y) : parse x = parse y := by
  obtain ⟨_,hx,hy,_⟩ := h.tree
  exact hx.trans hy.symm

theorem SameTokens.normalized (h : SameTokens x y) : Source.lex x = Source.lex y := by
  obtain ⟨_,hx,hy⟩ := h
  exact hx.normalized.trans hy.normalized.symm

theorem SameTokens.original (h : SameTokens x y) :
    ∃ a b ts, a.toUTF8 = x ∧ b.toUTF8 = y ∧ tokens a = some ts ∧ tokens b = some ts := by
  obtain ⟨ts,hx,hy⟩ := h
  obtain ⟨a,ha,hx⟩ := hx.utf8
  obtain ⟨b,hb,hy⟩ := hy.utf8
  exact ⟨a,b,ts,ha,hb,hx,hy⟩

theorem SameFile.symm (h : SameFile parse valid x y) : SameFile parse valid y x := by
  obtain ⟨ts,hx,hy⟩ := h.tokens
  obtain ⟨a,ha,hb,hc⟩ := h.tree
  exact ⟨⟨ts,hy,hx⟩,a,hb,ha,hc⟩

theorem SameFile.trans (h : SameFile parse valid x y) (k : SameFile parse valid y z) :
    SameFile parse valid x z := by
  obtain ⟨ts,hx,hy⟩ := h.tokens
  obtain ⟨us,hy',hz⟩ := k.tokens
  have eq := Option.some.inj ((lex_iff.mpr hy).symm.trans (lex_iff.mpr hy'))
  subst us
  obtain ⟨a,ha,hb,hc⟩ := h.tree
  exact ⟨⟨ts,hx,hz⟩,a,ha,k.parsed.symm.trans hb,hc⟩

theorem SameFiles.symm (h : SameFiles L F) : SameFiles F L :=
  ⟨h.verifier.symm,h.key.symm⟩

theorem SameFiles.trans (h : SameFiles L F) (k : SameFiles F R) : SameFiles L R :=
  ⟨h.verifier.trans k.verifier,h.key.trans k.key⟩

theorem SameFiles.checked (h : SameFiles L F) : check L F = true := check_iff.mpr h

#assert_axioms check_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms SameTokens.original [propext, Classical.choice, Quot.sound] native []
#assert_axioms SameFiles.trans [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parity
