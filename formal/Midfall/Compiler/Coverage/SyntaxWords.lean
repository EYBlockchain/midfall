import Midfall.Compiler.Coverage.SyntaxFragments

/-! Literal and symbolic splice points for Yul and Solidity emission. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open YulSemantics.EVM

open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)

variable {cs ds : Chars} {ts : Toks} {n : Nat} {x : String}

private theorem scan_word {c : Char} (h : WordChar c) (cs w : Chars) (out : List Glyph) :
    scan (c :: cs) false w out = scan cs false (c::w) out := by
  have hi : (Source.identChar c && decide (c.toNat < 128)) = true :=
    Bool.and_eq_true_iff.mpr ⟨h.1,decide_eq_true h.2⟩
  rw [scan.eq_10,ite_eq_left hi]
  all_goals intros; subst c; contradiction

private theorem word (hc : ∀ c ∈ cs, WordChar c) (w rest : Chars) (out : List Glyph) :
    scan (cs ++ rest) false w out = scan rest false (cs.reverse ++ w) out := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append,scan_word (hc _ List.mem_cons_self),List.reverse_cons,List.append_assoc]
    exact ih (fun _ h => hc _ (List.mem_cons_of_mem _ h)) _

def delims : List Char := [' ','\n','\t',',',')','(',';','{','}']

def Delimiter (cs : Chars) : Prop := ∃ c rest, cs = c :: rest ∧ c ∈ delims

instance (cs : Chars) : Decidable (Delimiter cs) :=
  decidable_of_iff (cs.head?.any (delims.contains ·) = true) (by
    cases cs <;> simp [Delimiter])

private theorem delimiter {w : Chars} {ts gs : List Glyph}
    (h : Delimiter cs) (hf : flush w ts = some gs) (rest : Chars) :
    scan (cs ++ rest) false w ts = scan (cs ++ rest) false [] gs := by
  obtain ⟨c,xs,rfl,hc⟩ := h
  have hm : (Source.identChar c && decide (c.toNat < 128)) = false ∧
       c ≠ '.' ∧ c ≠ '/' ∧ c ≠ ':' ∧ c ≠ '-' ∧ c ≠ '&' ∧ c ≠ '=' ∧ c ≠ '"' := by
    simp only [delims,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hi,hd,h1,h2,h3,h4,h5,h6⟩ := hm
  rw [List.cons_append,scan.eq_10 w,scan.eq_10 []]
  · simp only [hi,beq_eq_false_iff_ne.mpr hd,Bool.false_and,Bool.false_eq_true,ite_false,
      hf,show flush [] gs = some gs from rfl]
  all_goals intros; contradiction

theorem Numeral.out {gs : List Glyph} (h : Numeral cs n) (hd : Delimiter ds)
    (hs : Emits ds gs) : Emits (cs ++ ds) (.number cs n :: gs) := by
  refine ⟨?_,List.forall_mem_cons.mpr ⟨h.spelling,hs.legal⟩⟩
  intro rest acc
  have hf : flush cs.reverse acc = some (.number cs n :: acc) := by
    rw [flush,List.reverse_reverse]
    obtain ⟨c,ds,e,hi⟩ := h.first
    have parsed := h.parsed
    subst cs
    simp only [hi,ite_true,←Lex.numeral_eq,parsed,Option.map_some]
  rw [List.append_assoc,word h.digits,List.append_nil,delimiter hd hf,hs.step,
    List.reverse_cons,List.append_assoc]
  rfl

theorem Numeral.emit (h : Numeral cs n) (hd : Delimiter ds) (b : Piece ds ts) :
    Piece (cs ++ ds) (toString n :: ts) := by
  obtain ⟨gs,hs,rfl⟩ := b
  exact ⟨_,h.out hd hs,rfl⟩

theorem identifier_out {gs : List Glyph} (h : Scope.Grammar.Word x)
    (hd : Delimiter ds) (hs : Emits ds gs) : Emits (x.toList ++ ds) (.identifier x.toList :: gs) := by
  refine ⟨?_,List.forall_mem_cons.mpr ⟨?_,hs.legal⟩⟩
  · intro rest acc
    have hf : flush x.toList.reverse acc = some (.identifier x.toList :: acc) := by
      have hn : x.toList ≠ [] := by
        intro e; exact h.1 (String.toList_inj.mp (e.trans String.toList_empty.symm))
      obtain ⟨a,xs,eq⟩ := List.exists_cons_of_ne_nil hn
      have ha := h.2.1
      simp only [String.front_eq,String.front?_eq,eq,List.head?_cons,Option.getD_some] at ha
      rw [flush,List.reverse_reverse,eq]
      simp only [ha,Bool.false_eq_true,ite_false]
    have hi : ∀ c ∈ x.toList, WordChar c := by
      intro c hc
      obtain ⟨lt,k⟩ := h.2.2 _ hc
      refine ⟨?_,lt⟩
      simp only [Source.identChar,Bool.or_eq_true,beq_iff_eq]
      exact .inl k
    rw [List.append_assoc,word hi,List.append_nil,delimiter hd hf,hs.step,
      List.reverse_cons,List.append_assoc]
    rfl
  · rw [Glyph.ok,Bool.and_eq_true,Lex.Local.wordOK_iff,String.ofList_toList,bne_iff_ne]
    refine ⟨h,fun e => ?_⟩
    obtain rfl := String.toList_inj.mp e
    exact (by decide +kernel : ¬Scope.Grammar.Word license) h

theorem identifier (h : Scope.Grammar.Word x) (hd : Delimiter ds) (b : Piece ds ts) :
    Piece (x.toList ++ ds) (x :: ts) := by
  obtain ⟨gs,hs,rfl⟩ := b
  refine ⟨_,identifier_out h hd hs,?_⟩
  simp only [words,List.flatMap_cons,Glyph.words,String.ofList_toList,List.cons_append,List.nil_append]

theorem name (h : SafeName x) : Scope.Grammar.Word x := by
  have hi := h.1
  rw [Text.ident_eq] at hi
  simp only [Text.identTok,Bool.and_eq_true,Bool.not_eq_true'] at hi
  refine ⟨?_,hi.1.1.2,h.2.1⟩
  rintro rfl
  exact Bool.false_ne_true hi.1.1.1.symm

theorem operator (op : YulSemantics.EVM.Op) : Scope.Grammar.Word (opName op) := by
  cases op <;> decide +kernel

theorem Piece.replicate (n : Nat) : Piece (List.replicate n ' ') [] := by
  induction n with
  | zero => exact .empty
  | succ n ih =>
    rw [List.replicate_succ]
    exact (show Piece [' '] [] from literal (by decide +kernel)).append ih

#assert_axioms Numeral.emit [propext, Classical.choice, Quot.sound] native []
#assert_axioms identifier [propext, Classical.choice, Quot.sound] native []
#assert_axioms name [propext, Classical.choice, Quot.sound] native []
#assert_axioms operator [propext, Classical.choice, Quot.sound] native []
#assert_axioms Piece.replicate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
