import Midfall.Compiler.Permissions.Dialect

/-!
A single permitted closed run is sufficient for three observations.
It is an execution in the closed evaluator semantics, in the verifier
dialect for any environment and in the memory-restricted dialect.
The proof transports whole derivations, including function lookup
and short-circuiting exits, between identical machines with additional
builtin outcomes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

/-- Permitted local instructions only. No external operation occurs
in a successful derivation for this machine. -/
def localOps (floor : Nat) : Oracle :=
  fun op args s z => Permit floor op args ∧ stepOp op args s = some z

@[reducible] def localEvm (floor : Nat) := machine (localOps floor)

namespace Lift

variable {i j : Oracle} {c : ExternalCalls} {g : ExternalGas}
  {floor : Nat} {s t : EvmState} {o : Outcome}
  {V W : VEnv (machine i)} {f : FunEnv (machine i)} {b : Block Op}

def Le (i j : Oracle) : Prop := ∀ {op args s z}, i op args s z → j op args s z

def redecl (j : Oracle) (d : FDecl (machine i)) : FDecl (machine j) :=
  ⟨d.params,d.rets,d.body⟩

def scope (j : Oracle) (fs : FScope (machine i)) : FScope (machine j) :=
  fs.map fun p => (p.1,redecl j p.2)

def stack (j : Oracle) (fs : FunEnv (machine i)) : FunEnv (machine j) :=
  fs.map (scope j)

theorem enters (j : Oracle) (b : Block Op) (f : FunEnv (machine i)) :
    stack j (hoist (machine i) b :: f) = hoist (machine j) b :: stack j f := by
  rw [stack,List.map_cons]
  congr 1
  induction b with
  | nil => rfl
  | cons h t ih =>
    cases h <;> simp only [hoist,List.filterMap_cons] <;>
      first | exact ih | exact congrArg (List.cons _) ih

theorem finds (j : Oracle) (f : FunEnv (machine i)) (fn : Ident) :
    lookupFun (stack j f) fn =
      (lookupFun f fn).map fun p => (redecl j p.1,stack j p.2) := by
  induction f with
  | nil => rfl
  | cons fs f ih =>
    have e : (scope j fs).find? (fun p => p.1 = fn) =
        (fs.find? fun p => p.1 = fn).map fun p => (p.1,redecl j p.2) := by
      rw [scope,List.find?_map]
      rfl
    change lookupFun (scope j fs :: stack j f) fn = _
    rw [lookupFun,lookupFun,e]
    cases fs.find? (fun p => p.1 = fn) with
    | none => exact ih
    | some p => rfl

def result (j : Oracle) : Res (machine i) → Res (machine j)
  | .eres (.vals vs st) => .eres (.vals vs st)
  | .eres (.halt st) => .eres (.halt st)
  | .sres V st out => .sres V st out

theorem set (j : Oracle) (V : VEnv (machine i)) (x : String) (w : U256) :
    VEnv.set V x w = VEnv.set (D := machine j) V x w := by
  induction V with
  | nil => rfl
  | cons p v ih =>
    simp only [VEnv.set]
    split
    · rfl
    · rw [ih]

theorem sets (j : Oracle) (V : VEnv (machine i)) (xs : List String) (vs : List U256) :
    VEnv.setMany V xs vs = VEnv.setMany (D := machine j) V xs vs := by
  unfold VEnv.setMany
  generalize xs.zip vs = ps
  induction ps generalizing V with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,List.foldl_cons,set j]
    exact ih _

theorem switchEq (i j : Oracle) (w : U256)
    (cases : List (Literal × Block Op)) (other : Option (Block Op)) :
    selectSwitch (machine i) w cases other = selectSwitch (machine j) w cases other := by
  have hf : (cases.find? (fun p => decide (w = (machine i).litValue p.1))) =
      cases.find? (fun p => decide (w = (machine j).litValue p.1)) := rfl
  unfold selectSwitch
  rw [hf]
  split <;> rfl

set_option maxHeartbeats 800000 in
theorem step (le : Le i j) {a : Code Op} {z : Res (machine i)}
    (he : Step (machine i) f V s a z) :
    Step (machine j) (stack j f) V s a (result j z) := by
  induction he with
  | lit => exact .lit
  | var hv => exact .var hv
  | builtinOk _ hb ih => exact .builtinOk ih (le hb)
  | builtinHalt _ hb ih => exact .builtinHalt ih (le hb)
  | builtinArgsHalt _ ih => exact .builtinArgsHalt ih
  | callOk _ hl hn _ ho ih ib =>
    exact .callOk ih (by rw [finds,hl];rfl) hn ib ho
  | callHalt _ hl hn _ ih ib => exact .callHalt ih (by rw [finds,hl];rfl) hn ib
  | callArgsHalt _ ih => exact .callArgsHalt ih
  | argsNil => exact .argsNil
  | argsCons _ _ ih it => exact .argsCons ih it
  | argsRestHalt _ ih => exact .argsRestHalt ih
  | argsHeadHalt _ _ ih it => exact .argsHeadHalt ih it
  | funDef => exact .funDef
  | block _ ih => rw [enters] at ih;exact .block ih
  | letZero => exact .letZero
  | letVal _ hn ih => exact .letVal ih hn
  | letHalt _ ih => exact .letHalt ih
  | assignVal _ hn ih => rw [result,sets j];exact .assignVal ih hn
  | assignHalt _ ih => exact .assignHalt ih
  | exprStmt _ ih => exact .exprStmt ih
  | exprStmtHalt _ ih => exact .exprStmtHalt ih
  | ifTrue _ h _ ih ib => exact .ifTrue ih h ib
  | ifFalse _ h ih => exact .ifFalse ih h
  | ifHalt _ ih => exact .ifHalt ih
  | switchExec _ _ ih ib => rw [switchEq i j] at ib; exact .switchExec ih ib
  | switchHalt _ ih => exact .switchHalt ih
  | forLoop _ _ hi hl => rw [enters] at hi hl; exact .forLoop hi hl
  | forInitHalt _ hi => rw [enters] at hi;exact .forInitHalt hi
  | «break» => exact .break
  | «continue» => exact .continue
  | «leave» => exact .leave
  | seqNil => exact .seqNil
  | seqCons _ _ ih it => exact .seqCons ih it
  | seqStop _ hn ih => exact .seqStop ih hn
  | loopDone _ h ih => exact .loopDone ih h
  | loopCondHalt _ ih => exact .loopCondHalt ih
  | loopStep _ h _ hk _ _ ih ib ip il => exact .loopStep ih h ib hk ip il
  | loopPostHalt _ h _ hk _ ih ib ip => exact .loopPostHalt ih h ib hk ip
  | loopBreak _ h _ ih ib => exact .loopBreak ih h ib
  | loopLeave _ h _ ih ib => exact .loopLeave ih h ib
  | loopBodyHalt _ h _ ih ib => exact .loopBodyHalt ih h ib

theorem stmts (le : Le i j) (he : ExecStmts (machine i) [hoist (machine i) b] V s b W t o) :
    ExecStmts (machine j) [hoist (machine j) b] V s b W t o := by
  have h := step le he
  rw [enters] at h
  exact h

theorem closed (floor : Nat) : Le (localOps floor) evm.Builtin := fun h => h.2

set_option maxHeartbeats 1100000 in
theorem externals (c : ExternalCalls) (g : ExternalGas) :
    Le evm.Builtin (Dialect c g).Builtin := by
  intro op args s z h
  change stepOp op args s = some z at h
  change builtinWithExternal c ExternalCreates.none g op args s z
  cases op <;> first | exact h | simp [stepOp] at h

theorem permitted (c : ExternalCalls) (g : ExternalGas) {f : Nat} (hf : f ≤ floor) :
    Le (localOps floor) (Permissions.guarded c g f).Builtin := by
  intro op args s z h
  refine ⟨?_,externals c g ((closed floor) h)⟩
  have hp := h.1
  unfold Permit at hp ⊢
  split at hp <;> first
    | exact hp
    | exact hp.weaken hf
    | exact ⟨hp.1.weaken hf,hp.2.weaken hf⟩

#assert_axioms enters [propext, Quot.sound] native []
#assert_axioms finds [propext, Quot.sound] native []
#assert_axioms sets [propext, Quot.sound] native []
#assert_axioms step [propext, Quot.sound] native []
#assert_axioms stmts [propext, Quot.sound] native []
#assert_axioms closed [propext, Quot.sound] native []
#assert_axioms externals [propext, Quot.sound] native []
#assert_axioms permitted [propext, Classical.choice, Quot.sound] native []

end Lift

end Midfall.CheckedGenerator.Evaluator

