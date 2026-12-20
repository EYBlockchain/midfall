import Midfall.Compiler.Permissions.Sound

/-! Unrolled loops, including guards, body effects, posts and early exits. -/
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

theorem loop_start (h : Sound c g floor key prev) (hv : Binds address xs V)
    (hs : Valid key address heap s) (ok : evalLoop prev fs xs heap e post bdy = some u)
    (ev : EvalExpr (Dialect c g) (liftF (core c g) fs) V s e (.vals [w] t)) (hw : w ≠ 0) :
    EvalExpr (guarded c g floor) (liftF (restricted c g floor) fs) V s e (.vals [w] t) ∧
    ∃ m a, Valid key address m t ∧
      (next (prev.stmt fs xs m (.block bdy)) fun ys n =>
       next (prev.stmt fs ys n (.block post)) fun zs k =>
         prev.loop fs zs k e post bdy) = some a ∧ Extends a u := by
  unfold evalLoop at ok
  obtain ⟨exec,v,m,p,fit,hm,hp,ext⟩ := ExprSound.one h.expr hv hs ok ev
  cases v with
  | number x =>
    change x = w at fit
    subst x
    simp only [hw,ite_false] at hp
    exact ⟨exec,m,p,hm,hp,ext⟩
  | _ => contradiction

theorem block_normal {x : Result Vars} {f : Vars → Heap → Result Vars}
    (h : StmtSound c g floor key fs xs heap code x)
    (hv : Binds address xs V) (hs : Valid key address heap s)
    (ok : next x f = some u)
    (ev : Step (Dialect c g) (liftF (core c g) fs) V s code (.sres W t o))
    (ho : o = .normal ∨ o = .«continue») : o = .normal := by
  obtain ⟨_,hx,_⟩ := next_ok ok
  obtain ⟨_,cover⟩ := h hv hs hx ev
  rcases ho with rfl | rfl
  · rfl
  · exact False.elim cover

set_option maxHeartbeats 1000000 in
theorem loop_sound (h : Sound c g floor key prev) :
    StmtSound c g floor key fs xs heap (.loop e post bdy) (evalLoop prev fs xs heap e post bdy) := by
  intro address V s u W t o hv hs ok ev
  cases ev with
  | loopDone cond eq =>
    unfold evalLoop at ok
    obtain ⟨exec,v,m,p,fit,hm,hp,ext⟩ := ExprSound.one h.expr hv hs ok cond
    cases v with
    | number x =>
      have hx : x = (0 : U256) := Eq.trans fit eq
      rw [hx] at hp
      cases hp
      exact ⟨.loopDone exec eq,_,_,ext.1.symm,hv,hm⟩
    | _ => contradiction
  | loopCondHalt cond =>
    unfold evalLoop at ok
    exact ⟨.loopCondHalt (ExprSound.halt h.expr hv hs ok cond),True.intro⟩
  | loopStep cond ne body ho after rest =>
    obtain ⟨ec,m,p,hm,hp,ep⟩ := loop_start h hv hs ok cond ne
    cases block_normal h.stmt hv hm hp body ho
    obtain ⟨eb,_,_,q,hy,hn,hq,eq⟩ := StmtSound.step h.stmt hv hm hp body
    obtain ⟨ea,_,_,r,hz,hk,hr,er⟩ := StmtSound.step h.stmt hy hn hq after
    obtain ⟨el,cover⟩ := h.loop hz hk hr rest
    exact ⟨.loopStep ec ne eb (.inl rfl) ea el,((cover.lift er).lift eq).lift ep⟩
  | loopPostHalt cond ne body ho after =>
    obtain ⟨ec,m,p,hm,hp,ep⟩ := loop_start h hv hs ok cond ne
    cases block_normal h.stmt hv hm hp body ho
    obtain ⟨eb,_,_,q,hy,hn,hq,eq⟩ := StmtSound.step h.stmt hv hm hp body
    obtain ⟨ea,_⟩ := StmtSound.stops h.stmt hy hn hq after (by intro eq; cases eq)
    exact ⟨.loopPostHalt ec ne eb (.inl rfl) ea,True.intro⟩
  | loopBreak cond ne body =>
    obtain ⟨_,_,_,hm,hp,_⟩ := loop_start h hv hs ok cond ne
    obtain ⟨_,cover⟩ := StmtSound.stops h.stmt hv hm hp body (by intro eq; cases eq)
    exact False.elim cover
  | loopLeave cond ne body =>
    obtain ⟨ec,_,_,hm,hp,ep⟩ := loop_start h hv hs ok cond ne
    obtain ⟨eb,cover⟩ := StmtSound.stops h.stmt hv hm hp body (by intro eq; cases eq)
    exact ⟨.loopLeave ec ne eb,cover.lift ep⟩
  | loopBodyHalt cond ne body =>
    obtain ⟨ec,_,_,hm,hp,_⟩ := loop_start h hv hs ok cond ne
    obtain ⟨eb,_⟩ := StmtSound.stops h.stmt hv hm hp body (by intro eq; cases eq)
    exact ⟨.loopBodyHalt ec ne eb,True.intro⟩


#assert_axioms loop_start [propext, Classical.choice, Quot.sound] native []
#assert_axioms block_normal [propext, Classical.choice, Quot.sound] native []
#assert_axioms loop_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
