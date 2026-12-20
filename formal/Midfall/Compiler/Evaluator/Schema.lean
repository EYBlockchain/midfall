import Midfall.Compiler.Evaluator.Progress
import Midfall.Compiler.Evaluator.Source

/-!
The generated fallback copies a verifier frame into its original address
range, executes the same inlined numerator, and returns a compact vector.
The output region lies strictly below every input and result.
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

structure Ports extends QuotientExternal where
  output : Nat
  expected : Nat
  selectors : Nat
  count : Nat

def ports (l : Vm.Plan) (ext : QuotientExternal) : Ports :=
  ⟨ext,l.memory.quotientReturnMptr,Vm.Execution.resultSlot l,
    l.memory.selectorAccMptr,l.sortedSimple.length⟩

namespace Ports

def Fits (d : Ports) : Prop :=
  128 ≤ d.output ∧
  d.outputLen = 64 + 32*d.count ∧
  d.output + d.outputLen ≤ d.frameBase ∧
  d.frameEnd ≤ 2^256 ∧
  d.frameBase ≤ d.expected ∧
  d.expected+32 ≤ d.selectors ∧
  d.selectors + 32*d.count ≤ 2^256 ∧
  d.magic < 2^256

instance (d : Ports) : Decidable d.Fits := by unfold Fits;infer_instance

def Contains (d : Ports) (a : Window) : Prop :=
  d.frameBase ≤ a.base ∧ a.stop ≤ d.frameEnd

instance (d : Ports) (a : Window) : Decidable (d.Contains a) := by
  unfold Contains
  infer_instance

end Ports

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}

@[simp] theorem word_nat {n : Nat} (h : n < 2^256) : (word n).toNat = n := by
  rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

theorem word_add (p q : Nat) : word p + word q = word (p+q) :=
  (BitVec.ofNat_add ..).symm

theorem word_shift (p : Nat) : word p <<< (word 5).toNat = word (32*p) := by
  rw [word_nat (n := 5) (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  simp [word,Nat.mul_comm]

theorem Ports.Fits.frameLen (h : d.Fits) : d.frameLen < 2^256 := by
  unfold Ports.Fits QuotientExternal.frameEnd at h;omega

theorem Ports.Fits.frameBase (h : d.Fits) : d.frameBase < 2^256 := by
  unfold Ports.Fits QuotientExternal.frameEnd at h;omega

theorem Ports.Fits.output (h : d.Fits) : d.output < 2^256 := by
  unfold Ports.Fits QuotientExternal.frameEnd at h;omega

theorem Ports.Fits.outputLen (h : d.Fits) : d.outputLen < 2^256 := by
  unfold Ports.Fits QuotientExternal.frameEnd at h;omega

theorem Ports.Fits.word_in_frame (h : d.Fits) (ha : d.Contains a) (hi : i < a.count) :
    d.output ≤ a.base + 32*i ∧ a.base + 32*i+32 ≤ 2^256 := by
  unfold Ports.Fits at h
  unfold Ports.Contains Window.stop Window.length at ha
  omega

theorem Ports.Fits.expected (h : d.Fits) :
    d.output ≤ d.expected ∧ d.expected + 32 ≤ 2^256 := by unfold Ports.Fits at h;omega

theorem Ports.Fits.count (h : d.Fits) :
    d.count < 2^256 := by unfold Ports.Fits at h;omega

def guardZero (e : Expr Op) : Stmt Op :=
  .cond (.builtin .iszero [e]) [.exprStmt (.builtin .revert [num 0,num 0])]

def guardMemory (d : Ports) : Stmt Op :=
  .cond (.builtin .gt [.builtin .mload [num 64],num d.output])
    [.exprStmt (.builtin .revert [num 0,num 0])]

def guardSize (d : Ports) : Stmt Op :=
  guardZero (.builtin .eq [.builtin .calldatasize [],num d.frameLen])

def hydrate (d : Ports) : Stmt Op :=
  .exprStmt (.builtin .calldatacopy [num d.frameBase,num 0,num d.frameLen])

def guardWord (a : Window) (i : Nat) : Stmt Op :=
  guardZero (.builtin .eq [.builtin .mload [num (a.base+32*i)],num (a.atWord i).toNat])

def guards (a : Window) := (List.range a.count).map (guardWord a)

def entry (d : Ports) (a : Window) : Body :=
  [guardMemory d,guardSize d,hydrate d] ++ guards a ++
    [.letDecl ["r"] (some (num Midfall.Assumptions.r))]

def idx : Expr Op := .builtin .shl [num 5,.var "q_i"]

def compact (base : Expr Op) : Expr Op := .builtin .add [base,.builtin .add [num 64,idx]]

def slot (d : Ports) : Expr Op := .builtin .add [num d.selectors,idx]

def copyOne (dst src : Expr Op) : Stmt Op :=
  .exprStmt (.builtin .mstore [dst,.builtin .mload [src]])

def init : Body := [.letDecl ["q_i"] (some (num 0))]
def test (n : Nat) : Expr Op := .builtin .lt [.var "q_i",num n]
def next : Body := [.assign ["q_i"] (.builtin .add [.var "q_i",num 1])]

def copyWords (n : Nat) (dst src : Expr Op) : Body :=
  if n = 0 then [] else [.forLoop init (test n) next [copyOne dst src]]

def storeMagic (d : Ports) : Stmt Op :=
  .exprStmt (.builtin .mstore [num d.output,num d.magic])

def second (base : Expr Op) : Expr Op := .builtin .add [base,num 32]

def finish (d : Ports) : Body :=
  [storeMagic d,copyOne (second (num d.output)) (num d.expected)] ++
    copyWords d.count (compact (num d.output)) (slot d) ++
    [.exprStmt (.builtin .ret [num d.output,num d.outputLen])]

def fallback (d : Ports) (a : Window) (program : Body) : Body :=
  entry d a ++ program ++ finish d

#assert_axioms word_nat [propext] native []
#assert_axioms word_add [propext] native []
#assert_axioms word_shift [propext] native []
#assert_axioms Ports.Fits.word_in_frame [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

