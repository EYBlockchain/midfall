import Midfall.Compiler.Backend.ExampleFront
import Midfall.Compiler.Backend.Prologue
import Midfall.Compiler.Backend.KeySections

/-!
Syntax witnesses for the small fixture. A host-language pass supplies
candidate syntax only. All acceptance checks compare the witnesses to
the original definitions in kernel proofs.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance captureModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance captureModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


open Midfall.Lowering.GenAst
open Source (Body Header Verifier)


structure Common where
  probe : Body
  first : Body
  helpers : Body
  point : Body
  load : Body
  transcript : Body
  lagrange : Body
  repaired : Body
  guard : Body
  linear : Body
  pcs : Body
  pairing : Body
  trace : Body

structure Specific where
  head : Header
  numerator : Body

def capture (a : Artifact) : Option (Common × Specific) := do
  let v ← Source.verifier (sources a.output).1
  let pv := viewOf input a
  let B ← Direct.Structured.bindings input.vk input.E.delta a.output.out.plan
  let O ← (Direct.Structured.compile input.vk B.input).toOption
  return (⟨v.probe,v.first,emitHelpers pv,PointCheck.body pv,emitVkLoading pv,
    emitTranscriptParser pv,emitLagrange pv,Weights.emit pv,Direct.Structured.guardBody O,
    emitQuotientLin pv,emitPcsFromPlan pv,emitFinalPairing pv,emitTraceReturn pv⟩,
    ⟨v.head,Solidity.numerator a⟩)

def candidates : Option (Common × Specific × Specific) := do
  let q ← qEval.val.toOption
  let d ← dEval.val.toOption
  let fs ← Direct.parse d.build
  let (common,qvm) ← capture (.qvm q)
  let (_,direct) ← capture (.direct d fs)
  return (common,qvm,direct)


open Lean
deriving instance ToExpr for Op
deriving instance ToExpr for YulSemantics.Literal
deriving instance ToExpr for YulSemantics.Expr
deriving instance ToExpr for YulSemantics.Stmt
deriving instance ToExpr for Source.Header
deriving instance ToExpr for Common
deriving instance ToExpr for Specific

local syntax "fixtureSyntax%" : term
local elab_rules : term
  | `(fixtureSyntax%) => do
    let some value := candidates | throwError "fixture syntax could not be reconstructed"
    return toExpr value

set_option maxRecDepth 32768 in
def captured : Common × Specific × Specific := fixtureSyntax%

def pieces := captured.1
def vm := captured.2.1
def direct := captured.2.2


attribute [-instance] instToExprOp_midfall instToExprLiteral_midfall
  instToExprExpr_midfall instToExprStmt_midfall instToExprHeader instToExprCommon instToExprSpecific

inductive Edition where
  | base
  | guarded
  | stamped
  deriving DecidableEq,Repr

def Specific.second (z : Specific) (m : Edition) : Body :=
  mainGuardBlock ++ pieces.helpers ++ emitAccumulatorHelpers ++ mainLocals ++
  (if m = .stamped then pieces.point else []) ++ pieces.load ++ pieces.transcript ++
  (if m = .base then pieces.lagrange else pieces.repaired ++ pieces.guard) ++
  z.numerator ++ pieces.linear ++ pieces.pcs ++ pieces.pairing ++ pieces.trace

def Specific.verifier (z : Specific) (m : Edition) : Verifier :=
  ⟨z.head, pieces.probe, pieces.first, z.second m⟩

end Example
end Midfall.CheckedGenerator.Backend
