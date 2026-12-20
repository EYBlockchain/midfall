import Midfall.Compiler.Evaluator.Failure

/-! The repeated freshness check runs before the call and reads
both code size and projected hash from the current world. -/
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


instance (pin : Pin) (env : ExecEnv) (addr : U256) : Decidable (Pinned pin env addr) := by
  unfold Pinned
  infer_instance

theorem bool_and (x y : Bool) : b2w x &&& b2w y = b2w (x && y) := by
  cases x <;> cases y <;> decide

theorem bool_true {P : Prop} [Decidable P] (h : P) : b2w P ≠ 0 := by
  rw [decide_eq_true h]
  decide

theorem bool_false {P : Prop} [Decidable P] (h : ¬P) : b2w P = 0 := by
  rw [decide_eq_false h]
  rfl

theorem equality (support : Supports floor impl)
    (he : EvalExpr (machine impl) f V s e (.vals [w] t)) (n : Nat) :
    EvalExpr (machine impl) f V s (.builtin .eq [e,num n]) (.vals [b2w (w = word n)] t) :=
  .builtinOk (.argsCons (.argsCons .argsNil .lit) he) (support ⟨True.intro,rfl⟩)

theorem codeSize (support : Supports floor impl)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (f : FunEnv (machine impl)) (s : EvmState) :
    EvalExpr (machine impl) f V s (.builtin .extcodesize [target])
      (.vals [word (s.env.extCodeOf addr).length] s) :=
  .builtinOk (.argsCons .argsNil (.var hv)) (support ⟨True.intro,rfl⟩)

theorem codeHash (support : Supports floor impl)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (f : FunEnv (machine impl)) (s : EvmState) :
    EvalExpr (machine impl) f V s (.builtin .extcodehash [target])
      (.vals [projectedCodeHash s.env s.env.balanceOf addr] s) :=
  .builtinOk (.argsCons .argsNil (.var hv)) (support ⟨True.intro,rfl⟩)

theorem code_eval (support : Supports floor impl)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (pin : Pin)
    (f : FunEnv (machine impl)) (s : EvmState) :
    EvalExpr (machine impl) f V s (freshCode literals pin)
      (.vals [b2w (Pinned pin s.env addr)] s) := by
  have hx := equality support (codeSize support hv f s) pin.1
  have hy := equality support (codeHash support hv f s) pin.2.toNat
  rw [show word pin.2.toNat = pin.2 by simp [word]] at hy
  have both (P Q : Prop) [Decidable P] [Decidable Q] :
      decide (P ∧ Q) = (decide P && decide Q) := by
    by_cases x : P <;> by_cases y : Q <;> simp [x,y]
  simp only [Pinned,both,← bool_and]
  exact .builtinOk (.argsCons (.argsCons .argsNil hy) hx) (support ⟨True.intro,rfl⟩)

theorem local_addr (d : Ports) (hv : VEnv.get V "quotientEvaluator" = some addr) :
    VEnv.get (D := machine impl) (localVars d V) "quotientEvaluator" = some addr := hv

theorem local_init (d : Ports) (f : FunEnv (machine impl)) (V : VEnv (machine impl))
    (s : EvmState) :
    ExecStmt (machine impl) f V s (.letDecl ["q_out"] (some (num d.output)))
      (localVars d V) s .normal := .letVal (Plain.num V d.output f s) rfl

theorem pinned_eval (support : Supports floor impl)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (hp : Pinned pin s.env addr)
    (f : FunEnv (machine impl)) (d : Ports) :
    ExecStmts (machine impl) f V s
      ([.letDecl ["q_out"] (some (num d.output))] ++ pinnedCode literals (some pin))
      (localVars d V) s .normal :=
  .seqCons (local_init d f V s)
    (.seqCons (pass_exec support (code_eval support (local_addr d hv) pin f s)
      (bool_true hp)) .seqNil)

theorem stale_eval (support : Supports floor impl) (hf : Handler f)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (hp : ¬Pinned pin s.env addr)
    (d : Ports) :
    ExecStmts (machine impl) f V s (callBody literals d (some pin)) (localVars d V)
      (Solidity.reject s mismatch) .halt :=
  .seqCons (local_init d f V s)
    (.seqStop (fail_guard support hf (code_eval support (local_addr d hv) pin f s)
      (bool_false hp)) (by decide))

theorem stale (support : Supports floor impl) (hf : Handler f)
    (hv : VEnv.get V "quotientEvaluator" = some addr) (hp : ¬Pinned pin s.env addr)
    (l : Vm.Plan) (ext : QuotientExternal) :
    ExecStmts (machine impl) f V s (caller l ext (some pin)) V
      (Solidity.reject s mismatch) .halt :=
  Sequence.cons (Sequence.scope
    (stale_eval support (hf.push (callBody_hoist _ _ _)) hv hp (ports l ext))
    (by simp [localVars,restore]))

#assert_axioms bool_and [propext, Quot.sound] native []
#assert_axioms equality [propext, Quot.sound] native []
#assert_axioms code_eval [propext, Quot.sound] native []
#assert_axioms pinned_eval [propext, Quot.sound] native []
#assert_axioms stale [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

