import Midfall.Compiler.Evaluator.Responses
import Midfall.Compiler.Fail

/-!
The external-call block in the production verifier, with names intact
and with constant substitution. A file is checked against both trees.
Execution below requires the two expected runtime values explicitly.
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


abbrev Pin := Nat × Word256
abbrev Constants := String → Nat → Expr Op

def raw : Constants := fun name _ => .var name
def literals : Constants := fun _ value => num value

def mismatch : Nat := 0xa447d73e
def invalid : Nat := 0x3cc81b89

def target : Expr Op := .var "quotientEvaluator"
def pointer : Expr Op := .var "q_out"

def requireValue (e err : Expr Op) : Stmt Op :=
  .cond (.builtin .iszero [e]) [.exprStmt (.call "fail" [err])]

def freshCode (cs : Constants) (pin : Pin) : Expr Op :=
  .builtin .and [
    .builtin .eq [.builtin .extcodesize [target],cs "EXPECTED_QUOTIENT_LENGTH" pin.1],
    .builtin .eq [.builtin .extcodehash [target],cs "EXPECTED_QUOTIENT_CODEHASH_WORD" pin.2.toNat]]

def pinnedCode (cs : Constants) (pin : Option Pin) : Body :=
  match pin with
  | none => []
  | some pin => [requireValue (freshCode cs pin) (cs "ERR_VK_MISMATCH" mismatch)]

def invoke (d : Ports) : Expr Op :=
  .builtin .staticcall [.builtin .gas [],target,num d.frameBase,num d.frameLen,
    pointer,num d.outputLen]

def sizeOK (d : Ports) : Expr Op :=
  .builtin .eq [.builtin .returndatasize [],num d.outputLen]

def magicOK (d : Ports) : Expr Op :=
  .builtin .eq [.builtin .mload [pointer],num d.magic]

def unpack (cs : Constants) (d : Ports) : Body :=
  [copyOne (cs "QUOTIENT_EVAL_MPTR" d.expected) (second pointer)] ++
    copyWords d.count (.builtin .add [cs "SELECTOR_ACC_MPTR" d.selectors,idx]) (compact pointer)

def receiveBody (cs : Constants) (d : Ports) : Body :=
  let err := cs "ERR_QUOTIENT_PROGRAM_INVALID" invalid
  [requireValue (invoke d) err,requireValue (sizeOK d) err,requireValue (magicOK d) err] ++
    unpack cs d

def callBody (cs : Constants) (d : Ports) (pin : Option Pin) : Body :=
  [.letDecl ["q_out"] (some (cs "QUOTIENT_RETURN_MPTR" d.output))] ++
    pinnedCode cs pin ++ receiveBody cs d

def callerRaw (l : Vm.Plan) (ext : QuotientExternal) (pin : Option Pin) : Body :=
  [.block (callBody raw (ports l ext) pin)]

def caller (l : Vm.Plan) (ext : QuotientExternal) (pin : Option Pin) : Body :=
  [.block (callBody literals (ports l ext) pin)]

def checkCaller (cs : Table) (l : Vm.Plan) (ext : QuotientExternal) (pin : Option Pin) : Bool :=
  YulSemantics.SyntaxEq.stmtsBeq
    (Midfall.Lowering.Inline.inlineContractConstants cs (callerRaw l ext pin))
    (caller l ext pin)

theorem checkCaller_sound {cs : Table} {pin : Option Pin}
    (h : checkCaller cs l ext pin = true) :
    Midfall.Lowering.Inline.inlineContractConstants cs (callerRaw l ext pin) =
      caller l ext pin :=
  YulSemantics.SyntaxEq.stmtsBeq_eq _ _ h

def Pinned (pin : Pin) (env : ExecEnv) (addr : U256) : Prop :=
  word (env.extCodeOf addr).length = word pin.1 ∧
  projectedCodeHash env env.balanceOf addr = pin.2

def Valid (d : Ports) (resp : CallResponse) : Prop :=
  resp.success = true ∧ resp.returndata.length = d.outputLen ∧
    wordFrom resp.returndata 0 = word d.magic

def request (d : Ports) (s : EvmState) (addr amount : U256) : Call :=
  ⟨.staticcall,amount,addr,0,Request d s⟩

def received (d : Ports) (s : EvmState) (resp : CallResponse) : EvmState :=
  finishCall .staticcall s resp d.frameBase d.frameLen d.output d.outputLen

def localVars (d : Ports) (V : List (Ident × U256)) :=
  ("q_out",word d.output) :: V

theorem callBody_hoist (impl : Oracle) (d : Ports) (pin : Pin) :
    hoist (machine impl) (callBody literals d (some pin)) = [] := by
  by_cases h : d.count = 0 <;>
    simp [hoist,callBody,pinnedCode,receiveBody,unpack,copyWords,h,requireValue,copyOne]

#assert_axioms checkCaller_sound [propext, Quot.sound] native []
#assert_axioms callBody_hoist [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

