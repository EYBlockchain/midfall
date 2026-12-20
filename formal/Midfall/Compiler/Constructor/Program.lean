import Midfall.Compiler.SourceLink

/-!
A structural description of the complete assembly section of
require_eip2537_precompiles. It contains nine precompile calls and
the MCOPY test. One call must fail, two distinct pairing decisions
are observed, and the variable-length MSM uses the declared schedule.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)

abbrev Expr := YulSemantics.Expr YulSemantics.EVM.Op
abbrev Stmt := YulSemantics.Stmt YulSemantics.EVM.Op

structure Layout where
  wide : Nat
  pairs : Nat

def scratch : Nat := 4096

def Layout.words (l : Layout) := 5*l.pairs

def Layout.width (l : Layout) := 32*l.words

def Layout.Fits (l : Layout) : Prop :=
  0 < l.pairs ∧ scratch+800 ≤ l.wide ∧ l.wide+l.width ≤ 2^256 ∧
    Yul.g1MsmGasPairs l.pairs < 2^256

instance (l : Layout) : Decidable l.Fits := by unfold Layout.Fits; infer_instance

def addr (offset : Option Nat) : Expr :=
  match offset with
  | none => .var "scratch"
  | some n => .builtin .add [.var "scratch",num n]

inductive Test where
  | lit (n : Nat)
  | read (offset : Option Nat)
  | eq (a b : Test)
  | band (a b : Test)
  | bor (a b : Test)
  | iszero (a : Test)
  | twiceMod (a : Test)

def Test.emit : Test → Expr
  | .lit n => num n
  | .read i => .builtin .mload [addr i]
  | .eq a b => .builtin .eq [a.emit,b.emit]
  | .band a b => .builtin .and [a.emit,b.emit]
  | .bor a b => .builtin .or [a.emit,b.emit]
  | .iszero a => .builtin .iszero [a.emit]
  | .twiceMod a => .builtin .mulmod [a.emit,num 2,num r]

def zero4 : Test :=
  .bor (.bor (.read none) (.read (some 32))) (.bor (.read (some 64)) (.read (some 96)))

def equalsDouble (i : Nat) : Test :=
  .eq (.read (some (32*i))) (.lit (katG1DoubleWords.getD i 0))

def badDouble : Test :=
  .iszero (.band (.band (equalsDouble 0) (equalsDouble 1))
    (.band (equalsDouble 2) (equalsDouble 3)))

def reject : Body := [.exprStmt (.builtin .revert [num 0,num 0])]

inductive Probe where
  | inverse
  | addZero
  | addGen
  | scaleGen
  | subgroup
  | cancel
  | twice
  | wide
  | identity

def Probe.gas (l : Layout) : Probe → Nat
  | .inverse => Yul.modexpGasScheduled
  | .addZero | .addGen => Yul.g1AddGasScheduled
  | .scaleGen => Yul.g1MsmOnePairGasScheduled
  | .subgroup => 200000
  | .wide => Yul.g1MsmGasPairs l.pairs
  | .cancel | .twice | .identity => Yul.pairingTwoPairGasScheduled

def Probe.target : Probe → Nat
  | .inverse => 5
  | .addZero | .addGen => 11
  | .scaleGen | .subgroup | .wide => 12
  | .cancel | .twice | .identity => 15

def Probe.length (l : Layout) : Probe → Nat
  | .inverse => 192
  | .addZero | .addGen => 256
  | .scaleGen | .subgroup => 160
  | .wide => l.width
  | .cancel | .twice | .identity => 768

def Probe.size : Probe → Nat
  | .inverse | .cancel | .twice | .identity => 32
  | .addZero | .addGen | .scaleGen | .subgroup | .wide => 128

def Probe.src : Probe → String
  | .wide => "msm_scratch"
  | _ => "scratch"

def Probe.out : Probe → Option Nat
  | .cancel | .twice => some 768
  | _ => none

def Probe.test : Probe → Option Test
  | .inverse => some (.iszero (.eq (.twiceMod (.read none)) (.lit 1)))
  | .addZero | .wide => some zero4
  | .addGen | .scaleGen => some badDouble
  | .subgroup => none
  | .cancel => some (.iszero (.eq (.read (some 768)) (.lit 1)))
  | .twice => some (.iszero (.iszero (.read (some 768))))
  | .identity => some (.iszero (.eq (.read none) (.lit 1)))

def Probe.call (l : Layout) (p : Probe) : Expr :=
  .builtin .staticcall [num (p.gas l),num p.target,.var p.src,num (p.length l),
    addr p.out,num p.size]

def Probe.sizeCheck (p : Probe) : Expr :=
  .builtin .iszero [.builtin .eq [.builtin .returndatasize [],num p.size]]

def Probe.code (l : Layout) (p : Probe) : Body :=
  match p.test with
  | none => [.cond (p.call l) reject]
  | some t =>
    [.cond (.builtin .iszero [p.call l]) reject,
     .cond p.sizeCheck reject,.cond t.emit reject]

def clear (name : String) (n : Nat) : Stmt :=
  .forLoop [.letDecl ["off"] (some (num 0))]
    (.builtin .lt [.var "off",num (32*n)])
    [.assign ["off"] (.builtin .add [.var "off",num 32])]
    [.exprStmt (.builtin .mstore [.builtin .add [.var name,.var "off"],num 0])]

def put (i : Nat) (x : Expr) : Stmt :=
  .exprStmt (.builtin .mstore [addr (some (32*i)),x])

def write : List Nat → Nat → Body
  | [], _ => []
  | x :: xs, i => put i (num x) :: write xs (i+1)

def copy (offset : Nat) (src : Option Nat) (n : Nat) : Stmt :=
  .exprStmt (.builtin .mcopy [addr (some offset),addr src,num n])

def first : Body :=
  [.cond (.builtin .gt [.builtin .mload [num 64],num scratch])
      [.exprStmt (.builtin .mstore [num 0,.builtin .shl [num 224,num 0xc9888d23]]),
       .exprStmt (.builtin .revert [num 0,num 4])],
   .letDecl ["scratch"] (some (num scratch)),
   .exprStmt (.builtin .mstore [addr none,num 0x1234]),
   copy 32 none 32,
   .cond (Test.iszero (.eq (.read (some 32)) (.lit 0x1234))).emit reject]

def inverse (l : Layout) : Body :=
  write [32,32,32,2] 0 ++
    [put 4 (.builtin .sub [num r,num 2]),put 5 (num r)] ++ Probe.inverse.code l

def addition (l : Layout) : Body :=
  [clear "scratch" 24] ++ Probe.addZero.code l ++
    write katG1GenWords 0 ++ [copy 128 none 128] ++ Probe.addGen.code l

def scalar (l : Layout) : Body :=
  write (katG1GenWords ++ [2]) 0 ++ Probe.scaleGen.code l ++
    write (katOffSubgroupWords ++ [1]) 0 ++ Probe.subgroup.code l

def pairing (l : Layout) : Body :=
  write (katG1GenWords ++ katG2GenWords ++ katG1NegWords) 0 ++
    [copy 512 (some 128) 256] ++ Probe.cancel.code l ++
    write (katG1GenWords.drop 2) 14 ++ Probe.twice.code l

def large (l : Layout) : Body :=
  [clear "scratch" 24,.letDecl ["msm_scratch"] (some (num l.wide)),
    clear "msm_scratch" l.words] ++ Probe.wide.code l ++ Probe.identity.code l

def program (l : Layout) : Body :=
  first ++ inverse l ++ addition l ++ scalar l ++ pairing l ++ large l

def recover (b : Body) : Option Layout := do
  let tail := b.reverse
  let some (.letDecl _ (some (.lit (.number ptr)))) := (tail[7]? : Option Stmt) | none
  let some (.forLoop _ (.builtin .lt [_,.lit (.number n)]) _ _) := (tail[6]? : Option Stmt) | none
  return ⟨ptr,n/160⟩

end Midfall.CheckedGenerator.Constructor
