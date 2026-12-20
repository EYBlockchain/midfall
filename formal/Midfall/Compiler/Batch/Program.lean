import Midfall.Compiler.Batch.Layout

/-! Syntax of the complete batch and terminal pairing after constant substitution. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Batch

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Direct (num word number_eval)
open Vm.Execution (Expr Stmt Block)
open Opening (Outside Frame store copy copy_read returned returned_bytes returned_outside
  returned_frame returned_buffer bytesAt_add Curve)
open Midfall.LoweringV2.Blocks

variable {G : Type}
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}


def ptr : Expr := .var "batch_ptr"
def offset (k : Nat) : Expr := .builtin .add [ptr,num k]

def pack (l : Layout) : Block :=
  [.letDecl ["batch_ptr"] (some (num l.ptr)),
   .exprStmt (.builtin .mstore [ptr,num accPairingBatchDomainTag.toNat]),
   .exprStmt (.builtin .mstore [offset 32,.builtin .mload [num l.digest]]),
   Final.copy (offset 64) (num l.result.rhs) 128,
   Final.copy (offset 192) (num l.result.lhs) 128,
   Final.copy (offset 320) (num l.right) 128,
   Final.copy (offset 448) (num l.left) 128]

def digestExpr : Expr := .builtin .keccak256 [ptr,num 576]
def alphaName := "acc_pair_alpha"
def challenge : Block :=
  [.letDecl [alphaName] (some (.builtin .mod [digestExpr,.var "r"])),
   .cond (.builtin .iszero [.var alphaName]) [.assign [alphaName] (num 1)]]

def request (price addr len : Nat) (dst : Expr) : Stmt :=
  .cond (.var "success")
    [.assign ["success"] (.builtin .staticcall [num price,num addr,ptr,num len,dst,num 128]),
     .assign ["success"] (.builtin .and [.var "success",
       .builtin .eq [.builtin .returndatasize [],num 128]])]

def mix (src dst : Nat) : Block :=
  [Final.copy ptr (num src) 128,
   .exprStmt (.builtin .mstore [offset 128,.var alphaName]),
   request 12000 12 160 ptr,
   Final.copy (offset 128) (num dst) 128,
   request 375 11 256 (num dst)]

def block (l : Layout) : Block :=
  pack l ++ (challenge ++ (mix l.right l.result.rhs ++ mix l.left l.result.lhs))

def program (l : Layout) : Block :=
  .block (block l) :: Final.pairing l.result

/-- Check the *whole* closed fragment. This pins constants, literal gas
requests, addresses, input sizes, ordering and return-data checks. -/
def check (o : CertOut) (body : Block) : Bool :=
  let l := layout o.out.plan
  Final.check o && decide (Fits l) && YulSemantics.SyntaxEq.stmtsBeq body (program l)

theorem checked {o : CertOut} {body : Block} (ok : check o body = true) :
    Final.check o = true ∧ Fits (layout o.out.plan) ∧ body = program (layout o.out.plan) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,YulSemantics.SyntaxEq.stmtsBeq_eq _ _ ok.2⟩


#assert_axioms checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
