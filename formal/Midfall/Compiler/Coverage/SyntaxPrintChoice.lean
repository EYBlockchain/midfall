import Midfall.Compiler.Coverage.SyntaxPrintStmt

/-! A switch's first label closes the condition. Further labels and
the default arm may be absent from the printed form. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Print

open Midfall Midfall.Generator
open Scope Scope.Grammar Backend
open Source (Body Table Toks)
open Backend.Lex (Chars)
open YulSemantics (Stmt Literal ppExpr ppExprs ppStmts ppStmt ppLiteral ppCases pad)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {d i : Nat} {cs ds : Chars} {s t x : String} {ts us ws : Toks}
  {e : E} {es : List E} {b : Body} {l : Literal} {xs : Names}

variable {γ : Ctx} {n : Nat} {lineItem : S} {a c : Body} {ps rs : Names}
  {csx : Cases} {opt : Option Body}

def Trail (s : String) (ts : Toks) :=
  ∀ t us, Pending t us → Pending (t ++ s) (us ++ ts)

theorem Trail.nil : Trail "" [] := by
  intro t us h
  simpa only [String.append_empty,List.append_nil] using h

theorem Lead.trail (h : Lead s ts) : Trail s ts := fun _ _ h' => h'.then_ h

theorem Trail.append (h : Trail s ts) (k : Trail t us) : Trail (s ++ t) (ts ++ us) := by
  intro x xs v
  simpa only [String.append_assoc,List.append_assoc] using k _ _ (h _ _ v)

theorem case_row (i : Nat) (hl : LiteralOK l) (hb : Doc b) :
    Lead ("\n" ++ pad i ++ "case " ++ ppLiteral l ++ " {\n" ++
      ppStmts opName (i+1) b ++ pad i ++ "}") (["case",Grammar.literal l] ++ braces (body b)) := by
  have tag : Full "case " ["case"] := fixed (by decide) (by decide +kernel)
  have q := (((newline.append (padding i)).append tag).append ((literal_word hl).close space)).append
    (hb.braces i).full
  simpa only [show " {\n" = " " ++ "{\n" from rfl,String.append_assoc,
    List.append_nil,List.nil_append,List.cons_append] using q

theorem branches (i : Nat) (h : ∀ p ∈ csx, LiteralOK p.1 ∧ Doc p.2) :
    Trail (ppCases opName i csx) (Grammar.cases csx) := by
  induction csx with
  | nil => rw [ppCases,Grammar.cases]; exact Trail.nil
  | cons p ps ih =>
    obtain ⟨l,b⟩ := p
    rw [List.forall_mem_cons] at h
    rw [ppCases,Grammar.cases]
    exact (case_row i h.1.1 h.1.2).trail.append (ih h.2)

theorem fallback (i : Nat) (h : Doc (opt.getD [])) :
    Trail (match opt with
      | none => ""
      | some b => "\n" ++ pad i ++ "default {\n" ++ ppStmts opName (i+1) b ++ pad i ++ "}")
        (otherwise opt) := by
  cases opt with
  | none => rw [otherwise]; exact Trail.nil
  | some b =>
    have tag : Full "default " ["default"] := fixed (by decide) (by decide +kernel)
    change Doc b at h
    have q := (((newline.append (padding i)).append tag).append (h.braces i).full).trail
    simpa only [show "default {\n" = "default " ++ "{\n" from rfl,String.append_assoc,
      otherwise,List.append_nil,List.nil_append,List.cons_append] using q

theorem Form.switch (he : Expression e) (hl : Labels csx opt) (hc : ∀ p ∈ csx, Doc p.2)
    (hd : Doc (opt.getD [])) : Form (.switch e csx opt) := by
  intro i
  have tag : Full "switch " ["switch"] := fixed (by decide) (by decide +kernel)
  have hh := branches (csx := csx) i (fun p hp => ⟨hl.2.2 _ hp,hc _ hp⟩)
  have q := fallback i hd _ _ (hh _ _ (tag.prefix he))
  cases opt <;> rw [ppStmt,statement] <;> exact q

#assert_axioms Trail.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms case_row [propext, Classical.choice, Quot.sound] native []
#assert_axioms branches [propext, Classical.choice, Quot.sound] native []
#assert_axioms fallback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Form.switch [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Print
