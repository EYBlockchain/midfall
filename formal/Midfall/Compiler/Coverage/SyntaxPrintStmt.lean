import Midfall.Compiler.Coverage.SyntaxPrintExpr

/-! Faithful pretty printing of bindings, compound statements and function signatures. -/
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

def Form (item : S) := ∀ i, Pending (ppStmt opName i item) (statement item)
def Doc (b : Body) := ∀ i, Full (ppStmts opName i b) (body b)

theorem Doc.nil : Doc [] := fun _ => empty

theorem Doc.cons (h : Form lineItem) (ht : Doc b) : Doc (lineItem::b) := by
  intro i
  rw [ppStmts,body]
  have q := (((padding i).prefix (h i)).close newline).append (ht i)
  simpa only [List.append_nil,List.nil_append] using q

theorem Doc.braces (h : Doc b) (i : Nat) :
    Lead ("{\n" ++ ppStmts opName (i+1) b ++ pad i ++ "}") (Grammar.braces (body b)) := by
  have first : Lead "{" ["{"] := gap (by decide) (by decide) (by decide +kernel)
  have last : Full "}" ["}"] := fixed (by decide) (by decide +kernel)
  have q := ((((first.append newline.full).append (h (i+1))).append (padding i)).append last)
  simp only [List.append_nil,List.cons_append,List.nil_append] at q
  exact q

theorem Form.block (h : Doc b) : Form (.block b) := by
  intro i
  rw [ppStmt,statement]
  exact (h.braces i).full.pending

theorem space : Lead " " [] := gap (by decide) (by decide) (by decide)

theorem bind : Lead " := " [":","="] := gap (by decide) (by decide) (by decide +kernel)
theorem declaration : Full "let " ["let"] := fixed (by decide) (by decide +kernel)

theorem Form.declare (hx : Words xs) : Form (.letDecl xs none) := by
  intro i
  rw [ppStmt,statement]
  exact declaration.prefix (tuple hx)

theorem assignment (hx : Words xs) (he : Expression e) :
    Pending (String.intercalate ", " xs ++ " := " ++ ppExpr opName e) (assign xs e) :=
  ((tuple hx).close bind).prefix he

theorem Form.init (hx : Words xs) (he : Expression e) : Form (.letDecl xs (some e)) := by
  intro i
  rw [ppStmt,statement,String.append_assoc,String.append_assoc]
  simpa only [String.append_assoc,List.cons_append,List.nil_append] using declaration.prefix (assignment hx he)

theorem Form.assign (hx : Words xs) (he : Expression e) : Form (.assign xs e) := by
  intro i
  rw [ppStmt,statement]
  exact assignment hx he

theorem Form.cond (he : Expression e) (hb : Doc b) : Form (.cond e b) := by
  intro i
  have first : Full "if " ["if"] := fixed (by decide) (by decide +kernel)
  have q := (((first.prefix he).close space).append (hb.braces i).full).pending
  simpa only [ppStmt,statement,show " {\n" = " " ++ "{\n" from rfl,
    String.append_assoc,List.append_nil,List.nil_append,List.cons_append] using q

theorem Form.loop (ha : Doc a) (he : Expression e) (hc : Doc c) (hb : Doc b) :
    Form (.forLoop a e c b) := by
  intro i
  have first : Full "for " ["for"] := fixed (by decide) (by decide +kernel)
  have start := (first.append (ha.braces i).full).append space.full
  have middle := ((start.prefix he).close space).append (hc.braces i).full
  have q := ((middle.append space.full).append (hb.braces i).full).pending
  simpa only [ppStmt,statement,show "for {\n" = "for " ++ "{\n" from rfl,
    show "} " = "}" ++ " " from rfl,show " {\n" = " " ++ "{\n" from rfl,
    show "} {\n" = "}" ++ " " ++ "{\n" from rfl,
    String.append_assoc,List.append_nil,List.nil_append,List.cons_append,List.append_assoc] using q

theorem returns (hr : Words rs) :
    Full (if rs.isEmpty then " " else " -> " ++ String.intercalate ", " rs ++ " ")
      (if rs.isEmpty then [] else ["-",">"] ++ names rs) := by
  have arrow : Full " -> " ["-",">"] := fixed (by decide) (by decide +kernel)
  split
  · exact space.full
  · simpa only [List.append_nil] using (arrow.prefix (tuple hr)).close space

theorem Form.function (hf : Grammar.Word x) (hp : Words ps) (hr : Words rs) (hb : Doc b) :
    Form (.funDef x ps rs b) := by
  intro i
  have start : Full "function " ["function"] := fixed (by decide) (by decide +kernel)
  have l : Lead "(" ["("] := gap (by decide) (by decide) (by decide +kernel)
  have r : Lead ")" [")"] := gap (by decide) (by decide) (by decide +kernel)
  have sig := ((((start.prefix (word hf)).close l).prefix (tuple hp)).close r).append (returns hr)
  have q := (sig.append (hb.braces i).full).pending
  simpa only [ppStmt,statement,String.append_assoc,List.cons_append,List.nil_append] using q

#assert_axioms Doc.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Doc.braces [propext, Classical.choice, Quot.sound] native []
#assert_axioms Form.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms assignment [propext, Classical.choice, Quot.sound] native []
#assert_axioms Form.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Form.cond [propext, Classical.choice, Quot.sound] native []
#assert_axioms Form.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Form.function [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Print
