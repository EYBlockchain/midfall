import Midfall.Compiler.Permissions.Sound

/-! Right-to-left argument evaluation and short-circuit statement sequencing. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM

variable {key : Option (List UInt8)} {address : U256} {s t : EvmState}
  {heap a b : Heap} {p n : Nat}

variable {xs ys : Vars} {V W : List (Ident × U256)} {vs : Values} {ws : List U256}
  {v : Value} {w : U256} {ns : List Ident} {x : Ident}
variable {α β : Type} {r : Flow Values} {u t' : Flow Vars} {o : Outcome}
variable {c : ExternalCalls} {g : ExternalGas} {lim floor : Nat} {res : BuiltinResult U256 EvmState}
variable {prev : Engine} {fs : Funs} {e : Expr Op} {es : List (Expr Op)} {st : Stmt Op}
  {bdy post init : Block Op} {code : Code Op} {run : EResult (Dialect c g)}

theorem args_sound (h : Sound c g floor key prev) :
    ExprSound c g floor key fs xs heap (.args es) (evalArgs prev fs xs heap es) := by
  intro address V s r out hv hs ok ev
  cases ev with
  | argsNil =>
    cases ok
    exact ⟨.argsNil,_,_,rfl,.nil,hs⟩
  | argsCons tail head =>
    rw [evalArgs] at ok
    obtain ⟨et,vs,m,p,ht,hm,hp,ep⟩ := ExprSound.step h.args hv hs ok tail
    obtain ⟨eh,v,n,q,hh,hn,hq,eq⟩ := ExprSound.one h.expr hv hm hp head
    cases hq
    refine ⟨.argsCons et eh,?_⟩
    exact ⟨_,_,ep.1.symm.trans eq.1.symm,.cons hh ht,hn⟩
  | argsRestHalt rest =>
    rw [evalArgs] at ok
    exact ⟨.argsRestHalt (ExprSound.halt h.args hv hs ok rest),True.intro⟩
  | argsHeadHalt tail head =>
    rw [evalArgs] at ok
    obtain ⟨et,_,_,_,_,hm,hp,_⟩ := ExprSound.step h.args hv hs ok tail
    exact ⟨.argsHeadHalt et (ExprSound.halt h.expr hv hm hp head),True.intro⟩

theorem stmts_sound (h : Sound c g floor key prev) :
    StmtSound c g floor key fs xs heap (.stmts bdy) (evalStmts prev fs xs heap bdy) := by
  intro address V s u W t o hv hs ok ev
  cases ev with
  | seqNil =>
    cases ok
    exact ⟨.seqNil,_,_,rfl,hv,hs⟩
  | seqCons head tail =>
    rw [evalStmts] at ok
    obtain ⟨eh,_,_,_,hy,hm,hp,ep⟩ := StmtSound.step h.stmt hv hs ok head
    obtain ⟨et,ht⟩ := h.stmts hy hm hp tail
    exact ⟨.seqCons eh et,ht.lift ep⟩
  | seqStop head ho =>
    rw [evalStmts] at ok
    obtain ⟨eh,ht⟩ := StmtSound.stops h.stmt hv hs ok head ho
    exact ⟨.seqStop eh ho,ht⟩


#assert_axioms args_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms stmts_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
