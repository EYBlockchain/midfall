import Midfall.Compiler.Optimized.Generate
import Midfall.Compiler.Public.Correct
import Midfall.Compiler.Scope.Check

/-! A separate optimized Direct Solidity path. Preserve the canonical
release's VK, calldata, preflight, repaired weights, denominator guard
and opening. Replace only the numerator. Check the resulting constructor,
the raw source AST and the full constant-substituted assembly. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Midfall.Yul.Bridge (Obs WorldEq)
open Solidity (Bundle Released scope viewOf At Exact Rejects fresh)
open Release (Artifact BackendLaws)
open Direct (Build heap word)
open Direct.Structured (guardText guardBody)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {fuel : Nat} {b : Bundle} {a : Artifact}
  {o : Direct.Product} {fs : Block} {d : Build} {gen : Emit.Generated} {opts : Options}
  {product : PairingProduct} {gas : ExternalGas} {cd : Bytes}


open Midfall.Generator Midfall.Lowering.GenAst
open Solidity (routines remainder linearPart)

def files (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (d : Build) (body : Block) : Release.Files :=
  let m := b.base.output.out.model
  let p := partsOf m
  let preflight := Direct.indent (PointCheck.lines (viewOf gi b.base)) ++ "\n"
  let lines := (YulSemantics.ppStmts opName 0 (program d body)).splitOn "\n"
  let q := {d.render with block := lines}
  let ctx := {partialCtxOfVerifier m with quotientDirect := some q}
  let parts := {p with
    vkLoading := preflight ++ p.vkLoading
    lagrange := Weights.repairFor m.numInstances m.numNegLagranges p.lagrange ++ Direct.indent (guardText b.pieces) ++ "\n"
    quotientAndLinearization := renderQuotientAndLinearization ctx
      (renderQuotientHelpers ctx) (renderQuotientNumeratorBlock ctx)}
  ((renderHalo2Verifier (rootCtxOfVerifier m) parts).toUTF8,b.base.files.2)

def main (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (d : Build) (body : Block) : Block :=
  let pv := viewOf gi b.base
  mainGuardBlock ++ routines pv ++ mainLocals ++ PointCheck.body pv ++
    emitVkLoading pv ++ emitTranscriptParser pv ++ Weights.emit pv ++
    guardBody b.pieces ++ program d body ++ emitQuotientLin pv ++ remainder pv

def middle (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (d : Build) (body : Block) : Block :=
  let R := renderOf gi b.base.output
  Weights.closed R.consts R.pv ++ (guardedCode d b.pieces body ++ linearPart gi b.base)

def next (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (d : Build) (body : Block) : Block :=
  let R := renderOf gi b.base.output
  R.slice .transcriptParser ++ (middle gi b d body ++ Middle.rest gi b)

def assembly (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (d : Build)
    (body : Block) (addr : U256) : Block :=
  let R := renderOf gi b.base.output
  R.preBlock addr ++ (PointCheck.body R.pv ++ (R.slice .vkLoading ++ next gi b d body))

def matchesSource (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (d : Build) (body : Block) : Bool :=
  match Source.verifier a.files.1 with
  | none => false
  | some v => Source.compare a.out (main gi a.bundle d body) v &&
      YulSemantics.SyntaxEq.stmtsBeq (v.body 0) (assembly gi a.bundle d body 0)

def validate (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact)
    (d : Build) (body : Block) : Bool :=
  verify fuel d a.bundle.reads a.bundle.pieces body &&
    Constructor.validate gi a.files.1 && matchesSource gi a d body &&
    (Scope.check a.files && Permissions.check fuel a.out.out.plan.vk.runtimeBytes a.files.1)

def optimize (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (opts : Options)
    (ref : Artifact) : Option Artifact := do
  let .direct dir fs := ref.bundle.base | none
  let gen ← Emit.translate dir.build (constTableOf dir.result.out.model) fs opts
  let a := ref.withFiles (files gi ref.bundle dir.build gen.body)
  if validate fuel gi a dir.build gen.body then some a else none

def compile (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (opts : Options := {}) : Option Artifact :=
  (Release.compile fuel gi .direct).bind (optimize fuel gi opts)

def checkFiles (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (opts : Options)
    (pair : Release.Files) : Bool :=
  match compile fuel gi opts with
  | none => false
  | some a => decide (a.files = pair)



end Midfall.CheckedGenerator.Optimized

