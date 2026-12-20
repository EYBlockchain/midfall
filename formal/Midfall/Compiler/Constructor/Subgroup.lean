import Midfall.Compiler.Constructor.Program

/-!
The negative G1MSM probe is a real subgroup test. Its encoded point
lies on the curve and fails the r-torsion check. These computations
are closed kernel reductions on the public test vector.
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

def badPoint : Nat × Nat :=
  (4, 0xa989badd40d6212b33cffc3f3763e9bc760f988c9926b26da9dd85e928483446346b8ed00e1de5d5ea93e354abe706c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem badPoint_decodes : Yul.g1Of? (bytesOfWords katOffSubgroupWords) = some badPoint := by
  decide

theorem badPoint_on_curve : Yul.g1PointAddValid badPoint = true := by decide

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
theorem badPoint_invalid : Yul.g1PointMsmValid badPoint = false := by decide

#assert_axioms badPoint_decodes [propext] native []
#assert_axioms badPoint_on_curve [propext] native []
#assert_axioms badPoint_invalid [propext] native []

end Midfall.CheckedGenerator.Constructor
