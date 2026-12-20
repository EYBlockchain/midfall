import Midfall.Compiler.Scope.Language

/-!
A symmetric relation on code in two interpretations. It compares
literal *values*, all other expression constructors by identity, and
switches by the block selected at every possible input value. Helpers
are compared at their definitions, including nested lexical scopes.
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

namespace Interpretation

def select (L : Interpretation) (v : U256) (cs : Cases) (d : Option Body) : Body :=
  match cs.find? (fun p => decide (v = L.value p.1)) with
  | some p => p.2
  | none => d.getD []

theorem select_eq (L : Interpretation) (c : ExternalCalls) (gas : ExternalGas)
    (v : U256) (cs : Cases) (d : Option Body) :
    selectSwitch (machine L c gas) v cs d = L.select v cs d := by
  unfold selectSwitch select
  cases cs.find? (fun p => decide (v = L.value p.1)) <;> simp only [machine]

end Interpretation

inductive Similar (L R : Interpretation) : Code Op → Code Op → Prop
  | literal {a b} (left : L.allowed a) (right : R.allowed b) (he : L.value a = R.value b) :
      Similar L R (.expr (.lit a)) (.expr (.lit b))
  | variable {x} : Similar L R (.expr (.var x)) (.expr (.var x))
  | builtin {op a b} (args : Similar L R (.args a) (.args b)) :
      Similar L R (.expr (.builtin op a)) (.expr (.builtin op b))
  | call {f a b} (args : Similar L R (.args a) (.args b)) :
      Similar L R (.expr (.call f a)) (.expr (.call f b))
  | nil : Similar L R (.args []) (.args [])
  | more {e t a b}
      (head : Similar L R (.expr e) (.expr t)) (tail : Similar L R (.args a) (.args b)) :
      Similar L R (.args (e::a)) (.args (t::b))
  | block {a b} (body : Similar L R (.stmts a) (.stmts b)) :
      Similar L R (.stmt (.block a)) (.stmt (.block b))
  | «function» {f ps rs a b} (body : Similar L R (.stmts a) (.stmts b)) :
      Similar L R (.stmt (.funDef f ps rs a)) (.stmt (.funDef f ps rs b))
  | zero {xs} : Similar L R (.stmt (.letDecl xs none)) (.stmt (.letDecl xs none))
  | «init» {xs e t} (read : Similar L R (.expr e) (.expr t)) :
      Similar L R (.stmt (.letDecl xs (some e))) (.stmt (.letDecl xs (some t)))
  | assign {xs e t} (read : Similar L R (.expr e) (.expr t)) :
      Similar L R (.stmt (.assign xs e)) (.stmt (.assign xs t))
  | cond {e t a b} (read : Similar L R (.expr e) (.expr t))
      (body : Similar L R (.stmts a) (.stmts b)) :
      Similar L R (.stmt (.cond e a)) (.stmt (.cond t b))
  | «switch» {e t cs ds d f} (read : Similar L R (.expr e) (.expr t))
      (select : ∀ v, Similar L R (.stmts (L.select v cs d)) (.stmts (R.select v ds f))) :
      Similar L R (.stmt (.switch e cs d)) (.stmt (.switch t ds f))
  | loopStart {i j e t p q a b} (init : Similar L R (.stmts i) (.stmts j))
      (loop : Similar L R (.loop e p a) (.loop t q b)) :
      Similar L R (.stmt (.forLoop i e p a)) (.stmt (.forLoop j t q b))
  | effect {e t} (read : Similar L R (.expr e) (.expr t)) :
      Similar L R (.stmt (.exprStmt e)) (.stmt (.exprStmt t))
  | «exit» : Similar L R (.stmt .break) (.stmt .break)
  | «next» : Similar L R (.stmt .continue) (.stmt .continue)
  | «leave» : Similar L R (.stmt .leave) (.stmt .leave)
  | empty : Similar L R (.stmts []) (.stmts [])
  | cons {s u a b} (head : Similar L R (.stmt s) (.stmt u))
      (tail : Similar L R (.stmts a) (.stmts b)) :
      Similar L R (.stmts (s::a)) (.stmts (u::b))
  | «loop» {e t p q a b} (cond : Similar L R (.expr e) (.expr t))
      (post : Similar L R (.stmts p) (.stmts q))
      (body : Similar L R (.stmts a) (.stmts b)) :
      Similar L R (.loop e p a) (.loop t q b)

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

theorem Similar.symm {x y : Code Op} (h : Similar L R x y) : Similar R L y x := by
  induction h with
  | literal hl hr he => exact .literal hr hl he.symm
  | «variable» => exact .variable
  | builtin _ ih => exact .builtin ih
  | call _ ih => exact .call ih
  | nil => exact .nil
  | more _ _ ih it => exact .more ih it
  | block _ ih => exact .block ih
  | «function» _ ih => exact .function ih
  | zero => exact .zero
  | «init» _ ih => exact .init ih
  | assign _ ih => exact .assign ih
  | cond _ _ ih it => exact .cond ih it
  | «switch» _ _ ih it => exact .switch ih it
  | loopStart _ _ ih it => exact .loopStart ih it
  | effect _ ih => exact .effect ih
  | «exit» => exact .exit
  | «next» => exact .next
  | «leave» => exact .leave
  | empty => exact .empty
  | cons _ _ ih it => exact .cons ih it
  | «loop» _ _ _ ih ip ib => exact .loop ih ip ib

#assert_axioms Interpretation.select_eq [propext, Quot.sound] native []
#assert_axioms Similar.symm [] native []

end Midfall.CheckedGenerator.Scope

