import Midfall.Compiler.Scope.Relation

/-!
Transport function declarations and their defining lexical environments.
A call uses the exact hoisted body in its definition scope. No caller
locals are bundled into a function closure.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

inductive LinkedScope (L R : Interpretation) (c : ExternalCalls) (gas : ExternalGas) :
    FScope (machine L c gas) → FScope (machine R c gas) → Prop
  | nil : LinkedScope L R c gas [] []
  | cons {name ps rs a b fs gs}
      (body : Similar L R (.stmts a) (.stmts b))
      (rest : LinkedScope L R c gas fs gs) :
      LinkedScope L R c gas ((name,⟨ps,rs,a⟩)::fs) ((name,⟨ps,rs,b⟩)::gs)

inductive LinkedEnv (L R : Interpretation) (c : ExternalCalls) (gas : ExternalGas) :
    FunEnv (machine L c gas) → FunEnv (machine R c gas) → Prop
  | nil : LinkedEnv L R c gas [] []
  | cons {fs gs f g} (frame : LinkedScope L R c gas fs gs) (rest : LinkedEnv L R c gas f g) :
      LinkedEnv L R c gas (fs::f) (gs::g)

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

variable {fs : FScope (machine L c gas)} {gs : FScope (machine R c gas)}
  {f : FunEnv (machine L c gas)} {g : FunEnv (machine R c gas)}

theorem LinkedScope.symm (h : LinkedScope L R c gas fs gs) : LinkedScope R L c gas gs fs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.symm ih

theorem LinkedEnv.symm (h : LinkedEnv L R c gas f g) : LinkedEnv R L c gas g f := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.symm ih

theorem Similar.linked (c : ExternalCalls) (gas : ExternalGas)
    (h : Similar L R (.stmts a) (.stmts b)) :
    LinkedScope L R c gas (hoist (machine L c gas) a) (hoist (machine R c gas) b) := by
  induction a generalizing b with
  | nil => cases h; exact .nil
  | cons s a ih =>
    cases h with
    | cons hs ht =>
      have hr := ih ht
      cases hs <;> simp only [hoist,List.filterMap_cons] <;> try exact hr
      exact .cons (by assumption) hr

theorem LinkedScope.find (h : LinkedScope L R c gas fs gs) (x : String) :
    (fs.find? (fun p => p.1 = x) = none ∧ gs.find? (fun p => p.1 = x) = none) ∨
    ∃ n ps rs a b, fs.find? (fun p => p.1 = x) = some (n,⟨ps,rs,a⟩) ∧
      gs.find? (fun p => p.1 = x) = some (n,⟨ps,rs,b⟩) ∧
      Similar L R (.stmts a) (.stmts b) := by
  induction h with
  | nil => exact Or.inl ⟨rfl,rfl⟩
  | @cons n ps rs a b fs gs he _ ih =>
    simp only [List.find?_cons]
    cases decide (n = x)
    · exact ih
    · exact Or.inr ⟨n,ps,rs,a,b,rfl,rfl,he⟩

theorem LinkedEnv.lookup (h : LinkedEnv L R c gas f g)
    {x : String} {d : FDecl (machine L c gas)} {defEnv : FunEnv (machine L c gas)}
    (hf : lookupFun f x = some (d,defEnv)) :
    ∃ b env, lookupFun g x = some (⟨d.params,d.rets,b⟩,env) ∧
      Similar L R (.stmts d.body) (.stmts b) ∧ LinkedEnv L R c gas defEnv env := by
  induction h with
  | nil => contradiction
  | cons hs ht ih =>
    rw [lookupFun] at hf ⊢
    rcases hs.find x with ⟨hx,hy⟩ | ⟨n,ps,rs,a,b,hx,hy,he⟩
    · rw [hx] at hf
      rw [hy]
      exact ih hf
    · rw [hx] at hf
      cases hf
      rw [hy]
      exact ⟨_,_,rfl,he,.cons hs ht⟩

#assert_axioms LinkedScope.symm [propext, Quot.sound] native []
#assert_axioms LinkedEnv.symm [propext, Quot.sound] native []
#assert_axioms Similar.linked [propext, Quot.sound] native []
#assert_axioms LinkedScope.find [propext, Quot.sound] native []
#assert_axioms LinkedEnv.lookup [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

