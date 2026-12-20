import Midfall.Compiler.Scope.Execution
import Midfall.Compiler.Interface.Key
import Midfall.Compiler.Invoke

/-!
Whole-source semantics with declaration lookup. All four assembly
regions execute without invoking the constant inliner. Solidity
dispatch, fresh memory, Solidity locals, constructor guards, commit
and rollback are the same as the public source semantics.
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

open Solidity (fresh invalid returns Context)

namespace Lookup

def assembly (c : ExternalCalls) (gas : ExternalGas) (v : Verifier) (addr : U256)
    (st : EvmState) (o : Bridge.Obs) : Prop :=
  ∃ W t r, statements c gas v.head.constants [] st v.first W t r ∧
    if r = .normal then
      committed c gas v.head.constants st [("vk",addr)] t v.second o
    else o = ⟨committedState st t,r⟩

def invoke (c : ExternalCalls) (gas : ExternalGas) (v : Verifier)
    (C : Context) (cd : Bytes) (obs : Bridge.Obs) : Prop :=
  let st := fresh C.world cd
  match Solidity.dispatch C.world.callvalue cd with
  | .reject => obs = invalid st
  | .buildId => obs = returns st (Direct.word v.head.buildId)
  | .authorized => obs = returns st C.authorized
  | .verify => ∃ x, assembly c gas v C.authorized st x ∧ obs = Solidity.finish x

def Run (c : ExternalCalls) (gas : ExternalGas) (src : Bytes)
    (C : Context) (cd : Bytes) (obs : Bridge.Obs) : Prop :=
  ∃ v, Source.verifier src = some v ∧ invoke c gas v C cd obs

def smoke (c : ExternalCalls) (gas : ExternalGas) (v : Verifier)
    (st : EvmState) (o : Bridge.Obs) : Prop :=
  committed c gas v.head.constants st [] st v.probe o

def construct (c : ExternalCalls) (gas : ExternalGas) (v : Verifier)
    (W : ExecEnv) (args : Bytes) (res : Constructor.Result) : Prop :=
  match Constructor.admit W args with
  | .error bs => res = .revert bs
  | .ok addr => ∃ o, smoke c gas v (Constructor.entry W args) o ∧
      Constructor.finish v addr o = some res

def ConstructorRun (c : ExternalCalls) (gas : ExternalGas) (src : Bytes)
    (W : ExecEnv) (args : Bytes) (res : Constructor.Result) : Prop :=
  ∃ v, Source.verifier src = some v ∧ construct c gas v W args res

def KeyBody (c : ExternalCalls) (gas : ExternalGas) (src : Bytes)
    (st : EvmState) (out : Outcome) (t : EvmState) : Prop :=
  ∃ raw, Source.key src = some raw ∧ block c gas [] [] st raw [] t out

def KeyInit (c : ExternalCalls) (gas : ExternalGas) (src : Bytes)
    (W : ExecEnv) (o : Bridge.Obs) : Prop :=
  if W.callvalue ≠ 0 then (∃ b, Source.key src = some b) ∧ o = invalid (fresh W Bytes.empty)
  else KeyBody c gas src (fresh W Bytes.empty) o.outcome o.state

def KeyRun (c : ExternalCalls) (gas : ExternalGas) (src : Bytes)
    (W : ExecEnv) (code : List UInt8) : Prop :=
  W.callvalue = 0 ∧ ∃ t, KeyBody c gas src (fresh W Bytes.empty) .halt t ∧
    t.halted = some (.ret,code)

def PairRun (c : ExternalCalls) (gas : ExternalGas) (files : Files)
    (W : ExecEnv) (addr : U256) (args : Bytes) (world : ExecEnv) (res : Constructor.Result) : Prop :=
  ∃ code, KeyRun c gas files.2 W code ∧ world = Constructor.attached W addr code ∧
    ConstructorRun c gas files.1 world args res

end Lookup

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

variable {V W : List (String × U256)} {pre st post : EvmState} {out : Outcome}
  {o : Bridge.Obs} {addr : U256} {v : Verifier} {files : Files}
  {C : Solidity.Context} {cd : Bytes}

theorem Valid.assembly (h : Valid v) :
    Lookup.assembly c gas v addr st o ↔ Solidity.Assembly c gas v addr st o := by
  simp only [Lookup.assembly,Solidity.Assembly,h.first_exec,h.second.committed]
  rfl

theorem Valid.invoke (h : Valid v) :
    Lookup.invoke c gas v C cd o ↔ Solidity.Invoke c gas v C cd o := by
  unfold Lookup.invoke Solidity.Invoke
  cases Solidity.dispatch C.world.callvalue cd <;> simp only [h.assembly]

theorem Valid.smoke (h : Valid v) :
    Lookup.smoke c gas v st o ↔ Constructor.Smoke c gas v st o := by
  rw [Lookup.smoke,h.probe.committed,Constructor.Smoke,Solidity.stmts]
  rfl

theorem Valid.construct (h : Valid v) {env : ExecEnv} {args : Bytes} {res : Constructor.Result} :
    Lookup.construct c gas v env args res ↔ Constructor.Invoke c gas v env args res := by
  unfold Lookup.construct Constructor.Invoke
  cases Constructor.admit env args <;> simp only [h.smoke]

theorem Checked.calls (h : Checked files) (c : ExternalCalls) (gas : ExternalGas) :
    Lookup.Run c gas files.1 = Solidity.Run c gas files.1 := by
  funext C cd o
  obtain ⟨v,_,hp,_,_,hv⟩ := h.verifier
  simp only [Lookup.Run,Solidity.Run,hp,Option.some.injEq,exists_eq_left',hv.invoke]

theorem Checked.constructors (h : Checked files) (c : ExternalCalls) (gas : ExternalGas) :
    Lookup.ConstructorRun c gas files.1 = Constructor.Run c gas files.1 := by
  funext env args res
  obtain ⟨_,_,hp,_,_,hv⟩ := h.verifier
  simp only [Lookup.ConstructorRun,Constructor.Run,hp,Option.some.injEq,exists_eq_left',hv.construct]

theorem Checked.key_body (h : Checked files) (c : ExternalCalls) (gas : ExternalGas) :
    Lookup.KeyBody c gas files.2 = Source.Key.Runs c gas files.2 := by
  funext st exit t
  obtain ⟨_,_,hp,_,_,hv⟩ := h.key
  simp only [Lookup.KeyBody,Source.Key.Runs,hp,Option.some.injEq,exists_eq_left',hv.block]

theorem Checked.key_init (h : Checked files) (c : ExternalCalls) (gas : ExternalGas) :
    Lookup.KeyInit c gas files.2 = Solidity.Interface.KeyInit c gas files.2 := by
  funext env o
  rw [Lookup.KeyInit,Solidity.Interface.KeyInit,h.key_body]

theorem Checked.key_run (h : Checked files) (c : ExternalCalls) (gas : ExternalGas) :
    Lookup.KeyRun c gas files.2 = Constructor.KeyRun c gas files.2 := by
  funext env code
  rw [Lookup.KeyRun,Constructor.KeyRun,h.key_body]

theorem Checked.pairs (h : Checked files) (c : ExternalCalls) (gas : ExternalGas) :
    Lookup.PairRun c gas files = Constructor.PairRun c gas files := by
  funext env addr args world res
  rw [Lookup.PairRun,Constructor.PairRun,h.key_run,h.constructors]

#assert_axioms Valid.assembly [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.construct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.constructors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.key_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.key_init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.key_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.pairs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

