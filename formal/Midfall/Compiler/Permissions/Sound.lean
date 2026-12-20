import Midfall.Compiler.Permissions.Branches
import Midfall.Compiler.Permissions.Dialect
import Midfall.Compiler.Permissions.Dispatch

/-! Simulation invariant for the five classes of Yul derivations. -/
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

abbrev core (c : ExternalCalls) (g : ExternalGas) := (Dialect c g).Builtin

abbrev restricted (c : ExternalCalls) (g : ExternalGas) (floor : Nat) :=
  (guarded c g floor).Builtin

def retag (floor : Nat) : EResult (Dialect c g) → EResult (guarded c g floor)
  | .vals vs st => .vals vs st
  | .halt st => .halt st

def Corresponds (key : Option (List UInt8)) (address : U256) (r : Flow Values) :
    EResult (Dialect c g) → Prop
  | .vals ws t => Active key address r ws t
  | .halt _ => True

def ExprSound (c : ExternalCalls) (g : ExternalGas) (floor : Nat)
    (key : Option (List UInt8)) (fs : Funs) (xs : Vars) (heap : Heap)
    (code : Code Op) (x : Result Values) : Prop :=
  ∀ {address V s r out}, Binds address xs V → Valid key address heap s → x = some r →
    Step (Dialect c g) (liftF (core c g) fs) V s code (.eres out) →
    Step (guarded c g floor) (liftF (restricted c g floor) fs) V s code (.eres (retag floor out)) ∧
      Corresponds key address r out

def StmtSound (c : ExternalCalls) (g : ExternalGas) (floor : Nat)
    (key : Option (List UInt8)) (fs : Funs) (xs : Vars) (heap : Heap)
    (code : Code Op) (x : Result Vars) : Prop :=
  ∀ {address V s u W t o}, Binds address xs V → Valid key address heap s → x = some u →
    Step (Dialect c g) (liftF (core c g) fs) V s code (.sres W t o) →
    Step (guarded c g floor) (liftF (restricted c g floor) fs) V s code (.sres W t o) ∧
      Covers key address u W t o

structure Sound (c : ExternalCalls) (g : ExternalGas) (floor : Nat)
    (key : Option (List UInt8)) (prev : Engine) : Prop where
  expr : ∀ {fs xs heap e}, ExprSound c g floor key fs xs heap (.expr e) (prev.expr fs xs heap e)
  args : ∀ {fs xs heap es}, ExprSound c g floor key fs xs heap (.args es) (prev.args fs xs heap es)
  stmt : ∀ {fs xs heap st}, StmtSound c g floor key fs xs heap (.stmt st) (prev.stmt fs xs heap st)
  stmts : ∀ {fs xs heap ss}, StmtSound c g floor key fs xs heap (.stmts ss) (prev.stmts fs xs heap ss)
  loop : ∀ {fs xs heap e p b}, StmtSound c g floor key fs xs heap (.loop e p b)
    (prev.loop fs xs heap e p b)

theorem blocked_sound : Sound c g floor key blocked := by
  constructor <;> intros <;> (first | unfold ExprSound | unfold StmtSound) <;> intros <;> contradiction

/-- A normal expression reaches a continuation whose successful analysis
represents the concrete argument values and all resulting memory. -/
theorem ExprSound.step {x : Result Values} {f : Values → Heap → Result α} {out : Flow α}
    (h : ExprSound c g floor key fs xs heap code x)
    (hv : Binds address xs V) (hs : Valid key address heap s)
    (ok : next x f = some out)
    (ev : Step (Dialect c g) (liftF (core c g) fs) V s code (.eres (.vals ws t))) :
    Step (guarded c g floor) (liftF (restricted c g floor) fs) V s code (.eres (.vals ws t)) ∧
    ∃ vs mem post, Represents address vs ws ∧ Valid key address mem t ∧
      f vs mem = some post ∧ Extends post out := by
  obtain ⟨_,hx,_⟩ := next_ok ok
  obtain ⟨exec,active⟩ := h hv hs hx ev
  exact ⟨exec,Active.step ok hx active⟩

theorem ExprSound.one {x : Result Values} {f : Values → Heap → Result α} {out : Flow α}
    (h : ExprSound c g floor key fs xs heap code x)
    (hv : Binds address xs V) (hs : Valid key address heap s)
    (ok : next x f = some out)
    (ev : Step (Dialect c g) (liftF (core c g) fs) V s code (.eres (.vals [w] t))) :
    Step (guarded c g floor) (liftF (restricted c g floor) fs) V s code (.eres (.vals [w] t)) ∧
    ∃ v mem post, Fits address v w ∧ Valid key address mem t ∧
      f [v] mem = some post ∧ Extends post out := by
  obtain ⟨he,vs,m,p,hv,hs,hq,ext⟩ := h.step hv hs ok ev
  obtain ⟨v,rfl,hfit⟩ := Represents.one hv
  exact ⟨he,v,m,p,hfit,hs,hq,ext⟩

theorem ExprSound.halt {x : Result Values} {f : Values → Heap → Result α} {out : Flow α}
    (h : ExprSound c g floor key fs xs heap code x)
    (hv : Binds address xs V) (hs : Valid key address heap s)
    (ok : next x f = some out)
    (ev : Step (Dialect c g) (liftF (core c g) fs) V s code (.eres (.halt t))) :
    Step (guarded c g floor) (liftF (restricted c g floor) fs) V s code (.eres (.halt t)) := by
  obtain ⟨_,hx,_⟩ := next_ok ok
  exact (h hv hs hx ev).1

theorem StmtSound.step {x : Result Vars} {f : Vars → Heap → Result α} {out : Flow α}
    (h : StmtSound c g floor key fs xs heap code x)
    (hv : Binds address xs V) (hs : Valid key address heap s)
    (ok : next x f = some out)
    (ev : Step (Dialect c g) (liftF (core c g) fs) V s code (.sres W t .normal)) :
    Step (guarded c g floor) (liftF (restricted c g floor) fs) V s code (.sres W t .normal) ∧
    ∃ ys mem post, Binds address ys W ∧ Valid key address mem t ∧
      f ys mem = some post ∧ Extends post out := by
  obtain ⟨_,hx,_,k⟩ := next_ok ok
  obtain ⟨exec,ys,m,eq,hy,hm⟩ := h hv hs hx ev
  obtain ⟨p,hp,ext⟩ := k ys m eq
  exact ⟨exec,ys,m,p,hy,hm,hp,ext⟩

theorem StmtSound.stops {x : Result Vars} {f : Vars → Heap → Result Vars} {out : Flow Vars}
    (h : StmtSound c g floor key fs xs heap code x)
    (hv : Binds address xs V) (hs : Valid key address heap s)
    (ok : next x f = some out)
    (ev : Step (Dialect c g) (liftF (core c g) fs) V s code (.sres W t o)) (ho : o ≠ .normal) :
    Step (guarded c g floor) (liftF (restricted c g floor) fs) V s code (.sres W t o) ∧
      Covers key address out W t o := by
  obtain ⟨_,hx,e,_⟩ := next_ok ok
  obtain ⟨exec,cover⟩ := h hv hs hx ev
  exact ⟨exec,cover.stops ho e⟩


#assert_axioms blocked_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms ExprSound.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms ExprSound.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms ExprSound.halt [propext, Classical.choice, Quot.sound] native []
#assert_axioms StmtSound.step [propext, Classical.choice, Quot.sound] native []
#assert_axioms StmtSound.stops [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
