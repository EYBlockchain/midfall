import Midfall.Compiler.Evaluator.Caller

/-!
Rejection uses the actual hoisted fail helper. This proof also
applies to the permission-restricted dialect: the four returned
error bytes are produced in Solidity scratch space.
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

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}

variable {b : Body} {src : Bytes} {c : ExternalCalls} {g : ExternalGas}
  {xs : List (Ident × U256)} {o : Outcome} {bs : List UInt8}

open Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR bytesAt)
open Midfall.Generator (PlannedQuotient)
open Vm.Execution (vkBase ySlot Live Covered checkResults inputFields windows resultSlot selectorSlot)
open Direct.Structured (Bindings Output folded)
variable {l : Vm.Plan} {B : Bindings} {O : Output} {m : Vm.Memory}
  {G : Type} {vk : VerifyingKey FrR G} {out : CertOut}
  {plan : PlannedQuotient} {ext : QuotientExternal} {es : Direct.Terms r}

open Midfall.LoweringV2 (callsOf)
open Bridge.Evaluator (calleeState responseOf)
open YulSemantics.EVM (CallResponse CallKind)

variable {product : PairingProduct} {world : ExecEnv} {lyt : Layout}
  {addr : U256} {req : Call} {resp : CallResponse}
  {ys : List (Ident × U256)} {whole : Body} {c' : ExternalCalls}

variable {pin : Pin} {amount : U256} {err : Nat} {e : Expr Op}
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)


def Enabled (floor : Nat) (c : ExternalCalls) (g : ExternalGas) (impl : Oracle) : Prop :=
  ∀ {op args s z}, Permit floor op args → (Dialect c g).Builtin op args s z → impl op args s z

theorem Enabled.standard (floor : Nat) (c : ExternalCalls) (g : ExternalGas) :
    Enabled floor c g (Dialect c g).Builtin := fun _ h => h

theorem Enabled.guarded (c : ExternalCalls) (g : ExternalGas) {lim : Nat} (hl : lim ≤ floor) :
    Enabled floor c g (Permissions.guarded c g lim).Builtin := by
  intro op args s z permit exec
  refine ⟨?_,exec⟩
  unfold Permit at permit ⊢
  split at permit <;> first
    | exact permit
    | exact permit.weaken hl
    | exact ⟨permit.1.weaken hl,permit.2.weaken hl⟩

theorem Enabled.supports (h : Enabled floor c g impl) : Supports floor impl :=
  fun p => h p.1 (Lift.externals c g p.2)

def handlerDecl (impl : Oracle) : FDecl (machine impl) :=
  ⟨["sel"],[],(failFDecl (c := .none) (g := .none)).body⟩

def Handler (f : FunEnv (machine impl)) : Prop :=
  ∃ parent, lookupFun f "fail" = some (handlerDecl impl,parent)

theorem handler_of_fail {f : FunEnv (Dialect c g)} (h : Solidity.HasFail f) :
    Handler (impl := (Dialect c g).Builtin) f := h

theorem Handler.push (h : Handler f) {body : Body} (he : hoist (machine impl) body = []) :
    Handler (hoist (machine impl) body :: f) := by rw [he];exact h

theorem Handler.lift (h : Handler f) (j : Oracle) : Handler (Lift.stack j f) := by
  obtain ⟨parent,he⟩ := h
  rw [Handler,Lift.finds,he]
  exact ⟨_,rfl⟩

theorem report_step (s : EvmState) (err : Nat) :
    stepOp .mstore [word 0,word err <<< 224] s = some (.ok [] (Solidity.report s err)) := rfl

theorem revert_step (s : EvmState) (err : Nat) :
    stepOp .revert [word 0,word 4] (Solidity.report s err) = some (.halt (Solidity.reject s err)) :=
  rfl

theorem handler_exec (support : Supports floor impl) (f : FunEnv (machine impl))
    (s : EvmState) (err : Nat) :
    ExecStmt (machine impl) f [("sel",word err)] s (.block (handlerDecl impl).body)
      [("sel",word err)] (Solidity.reject s err) .halt := by
  let V : VEnv (machine impl) := [("sel",word err)]
  have wr : impl .mstore [word 0,word err <<< 224] s (.ok [] (Solidity.report s err)) :=
    support ⟨.inr (.inl (show 0+32 ≤ 64 by decide)),report_step s err⟩
  have halt : impl .revert [word 0,word 4] (Solidity.report s err)
      (.halt (Solidity.reject s err)) :=
    support ⟨.inr (.inl (show 0+4 ≤ 64 by decide)),revert_step s err⟩
  have shift (fs : FunEnv (machine impl)) :
      EvalExpr (machine impl) fs V s (.builtin .shl [num 224,.var "sel"])
        (.vals [word err <<< 224] s) := by
    refine .builtinOk (.argsCons (.argsCons .argsNil (.var (v := word err) rfl)) .lit)
      (support ⟨True.intro,?_⟩)
    rfl
  refine Sequence.scope (W := V) ?_ (by simp [V,restore])
  refine Step.seqCons (V1 := V) (st1 := Solidity.report s err) ?_ (Step.seqStop ?_ (by decide))
  · exact .exprStmt (.builtinOk (.argsCons (.argsCons .argsNil (shift _)) .lit) wr)
  · exact .exprStmtHalt (.builtinHalt (.argsCons (.argsCons .argsNil .lit) .lit)
      halt)

theorem fail_exec (support : Supports floor impl) (hf : Handler f)
    (V : VEnv (machine impl)) (s : EvmState) (err : Nat) :
    ExecStmt (machine impl) f V s (.exprStmt (.call "fail" [num err])) V
      (Solidity.reject s err) .halt := by
  obtain ⟨parent,he⟩ := hf
  exact .exprStmtHalt (.callHalt (.argsCons .argsNil .lit) he rfl
    (handler_exec support parent s err))

theorem iszero_eval (support : Supports floor impl)
    (he : EvalExpr (machine impl) f V s e (.vals [w] t)) :
    EvalExpr (machine impl) f V s (.builtin .iszero [e]) (.vals [b2w (w = 0)] t) :=
  .builtinOk (.argsCons .argsNil he) (support ⟨True.intro,rfl⟩)

theorem pass_exec (support : Supports floor impl)
    (he : EvalExpr (machine impl) f V s e (.vals [w] t)) (hw : w ≠ 0) :
    ExecStmt (machine impl) f V s (requireValue e (num err)) V t .normal :=
  .ifFalse (iszero_eval support he) (show b2w (w = 0) = 0 by rw [decide_eq_false hw];rfl)

theorem fail_guard (support : Supports floor impl) (hf : Handler f)
    (he : EvalExpr (machine impl) f V s e (.vals [w] t)) (hw : w = 0) :
    ExecStmt (machine impl) f V s (requireValue e (num err)) V (Solidity.reject t err) .halt := by
  refine .ifTrue (iszero_eval support he) (show b2w (w = 0) ≠ 0 by simp [b2w,hw])
    (Sequence.scope (W := V) ?_ (by simp [restore]))
  exact Sequence.cons (fail_exec support (hf.push rfl) V t err)

#assert_axioms Enabled.guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Enabled.supports [propext, Quot.sound] native []
#assert_axioms handler_of_fail [propext, Quot.sound] native []
#assert_axioms Handler.push [propext, Quot.sound] native []
#assert_axioms Handler.lift [propext, Quot.sound] native []
#assert_axioms handler_exec [propext, Quot.sound] native []
#assert_axioms fail_exec [propext, Quot.sound] native []
#assert_axioms pass_exec [propext, Quot.sound] native []
#assert_axioms fail_guard [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

