import Midfall.Compiler.Shell

/-!
The vendored syntax comparison proves soundness. For the reverse
direction of the parity test we also need reflexivity, recursively
through switch cases, nested functions and both loop blocks.
Headers and original assembly ASTs are compared before inlining.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parity

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Header Verifier)


open YulSemantics.SyntaxEq

mutual

theorem expr_self : ∀ e : Expr Op, exprBeq e e = true
  | .lit _ => by simp [exprBeq]
  | .var _ => by simp [exprBeq]
  | .builtin _ es => by simp only [exprBeq,beq_self_eq_true,exprs_self es,Bool.and_self]
  | .call _ es => by simp only [exprBeq,beq_self_eq_true,exprs_self es,Bool.and_self]

theorem exprs_self : ∀ es : List (Expr Op), exprsBeq es es = true
  | [] => rfl
  | e::es => by rw [exprsBeq,expr_self e,exprs_self es]; rfl

end

theorem optional_expr_self (e : Option (Expr Op)) : optionalExprBeq e e = true := by
  cases e with
  | none => rfl
  | some e => exact expr_self e

mutual

theorem stmt_self : ∀ s : Stmt Op, stmtBeq s s = true
  | .block b => by rw [stmtBeq,body_self b]
  | .funDef _ _ _ b => by simp [stmtBeq,body_self b]
  | .letDecl _ e => by simp [stmtBeq,optional_expr_self e]
  | .assign _ e => by simp [stmtBeq,expr_self e]
  | .cond e b => by rw [stmtBeq,expr_self e,body_self b];rfl
  | .switch e cs d => by rw [stmtBeq,expr_self e,cases_self cs,optional_self d];rfl
  | .forLoop i e p b => by rw [stmtBeq,body_self i,expr_self e,body_self p,body_self b];rfl
  | .exprStmt e => by rw [stmtBeq,expr_self e]
  | .break | .continue | .leave => by simp [stmtBeq]

theorem body_self : ∀ b : Body, stmtsBeq b b = true
  | [] => by simp [stmtsBeq]
  | s::b => by rw [stmtsBeq,stmt_self s,body_self b];rfl

theorem cases_self : ∀ cs : List (Literal × Body), casesBeq cs cs = true
  | [] => by simp [casesBeq]
  | (_,b)::cs => by simp [casesBeq,body_self b,cases_self cs]

theorem optional_self : ∀ b : Option Body, optionalStmtsBeq b b = true
  | none => by simp [optionalStmtsBeq]
  | some b => by rw [optionalStmtsBeq,body_self b]

end

theorem body_iff (x y : Body) : stmtsBeq x y = true ↔ x = y :=
  ⟨stmtsBeq_eq _ _,by rintro rfl;exact body_self _⟩

def headerEq (x y : Header) : Bool :=
  x.payload == y.payload && x.runtime == y.runtime && x.codehash == y.codehash &&
    x.buildId == y.buildId && x.params == y.params

theorem header_iff (x y : Header) : headerEq x y = true ↔ x = y := by
  cases x;cases y
  simp [headerEq,and_assoc]

def verifierEq (x y : Verifier) : Bool :=
  headerEq x.head y.head && stmtsBeq x.probe y.probe && stmtsBeq x.first y.first &&
    stmtsBeq x.second y.second

theorem verifier_iff (x y : Verifier) : verifierEq x y = true ↔ x = y := by
  cases x;cases y
  simp [verifierEq,header_iff,body_iff,and_assoc]

#assert_axioms body_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms verifier_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parity
