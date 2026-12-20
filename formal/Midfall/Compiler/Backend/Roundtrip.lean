import Midfall.Compiler.Backend.Lossless

/-!
Completeness of the existing full-file checks on valid reconstructed
scope derivations and the two verified lexical projections.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


open Scope Scope.Grammar YulSemantics.SyntaxEq
open Midfall.Generator.Certified Midfall.LoweringV2
open Source (Body Verifier)

mutual
theorem eq_expr (e : E) : exprBeq e e = true := by
  cases e with
  | lit l => rw [exprBeq]; exact beq_self_eq_true l
  | var x => rw [exprBeq]; exact beq_self_eq_true x
  | call f es => rw [exprBeq,beq_self_eq_true,eq_exprs es]; rfl
  | builtin op es => rw [exprBeq,beq_self_eq_true,eq_exprs es]; rfl

theorem eq_exprs (es : List E) : exprsBeq es es = true := by
  cases es with
  | nil => rw [exprsBeq]
  | cons e es => rw [exprsBeq,eq_expr e,eq_exprs es]; rfl
end

theorem eq_opt (e : Option E) : optionalExprBeq e e = true := by
  cases e with
  | none => rw [optionalExprBeq]
  | some e => rw [optionalExprBeq,eq_expr]

mutual
theorem eq_stmt (s : S) : stmtBeq s s = true := by
  cases s with
  | block a => rw [stmtBeq,eq_body a]
  | funDef _ _ _ a => simp only [stmtBeq,beq_self_eq_true,eq_body a,Bool.and_true]
  | letDecl _ e => rw [stmtBeq,beq_self_eq_true,eq_opt]; rfl
  | assign _ e => rw [stmtBeq,beq_self_eq_true,eq_expr]; rfl
  | cond e a => rw [stmtBeq,eq_expr,eq_body a]; rfl
  | «switch» e cs d => rw [stmtBeq,eq_expr,eq_arms cs,eq_default d]; rfl
  | forLoop i e p a => rw [stmtBeq,eq_body i,eq_expr,eq_body p,eq_body a]; rfl
  | exprStmt e => rw [stmtBeq,eq_expr]
  | «break» | «continue» | «leave» => rw [stmtBeq]

theorem eq_body (a : Body) : stmtsBeq a a = true := by
  cases a with
  | nil => rw [stmtsBeq]
  | cons s a => rw [stmtsBeq,eq_stmt s,eq_body a]; rfl

theorem eq_arms (cs : Cases) : casesBeq cs cs = true := by
  cases cs with
  | nil => rw [casesBeq]
  | cons p cs =>
    obtain ⟨l,a⟩ := p
    rw [casesBeq,beq_self_eq_true,eq_body a,eq_arms cs]
    rfl

theorem eq_default (d : Option Body) : optionalStmtsBeq d d = true := by
  cases d with
  | none => rw [optionalStmtsBeq]
  | some a => rw [optionalStmtsBeq,eq_body a]
end


variable {s : String} {v : Verifier}

theorem verifier_ok (h : Source.wellScoped v = true)
    (hs : Source.lex s.toUTF8 = some (Grammar.verifier v)) :
    Source.verifier s.toUTF8 = some v := by
  have hv := Scope.valid h
  exact Parse.verifier hs hv.table (Parse.resolved hv.probe.toResolved)
    (Parse.resolved hv.first.toResolved) (Parse.resolved hv.second.toResolved)

theorem verifier_scoped (h : Source.wellScoped v = true)
    (hs : Front v.head s.toList (Grammar.verifier v)) :
    Source.verifier s.toUTF8 = some v ∧ Scope.verifierCheck s.toUTF8 = true := by
  obtain ⟨ts,ht,hw,hh,_⟩ := hs
  have lex := ht.spelled hw
  have parsed := verifier_ok h lex.original.2
  refine ⟨parsed,?_⟩
  rw [Scope.verifierCheck,parsed,Parity.lex_iff.mpr lex.scanned]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨h,hw,hh⟩,ht.agreement⟩

theorem key_scoped {a : Body} (h : checkRegion [] [] a a = true)
    (hs : Prefix s.toList (Grammar.key a)) :
    Source.key s.toUTF8 = some a ∧ Scope.keyCheck s.toUTF8 = true := by
  obtain ⟨ts,ht,hw⟩ := hs
  have lex := ht.spelled hw
  have parsed := Parse.key lex.original.2 (Parse.resolved (checkRegion_sound h))
  refine ⟨parsed,?_⟩
  rw [Scope.keyCheck,parsed,Parity.lex_iff.mpr lex.scanned]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨h,hw⟩,ht.agreement⟩

theorem key_checked {vk : Halo2VerifyingKey} (h : vk.runtimeLen < 2^200)
    (a : Source.key s.toUTF8 = some (Source.Key.ast vk)) :
    Source.Key.check s.toUTF8 vk = true := by
  rw [Source.Key.check,a]
  simp only [h,decide_true,eq_body,Bool.and_true]

theorem compare {o : CertOut} (h : Source.pins o v)
    (f : v.first = abiGuardBlock o.out.model) :
    Source.compare o v.second v = true := by
  rw [Source.compare,f]
  simp only [h,decide_true,eq_body,Bool.and_true]

#assert_axioms eq_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms verifier_scoped [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_scoped [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
