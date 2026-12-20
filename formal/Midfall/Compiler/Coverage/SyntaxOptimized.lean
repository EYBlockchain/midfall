import Midfall.Compiler.Coverage.SyntaxAccess
import Midfall.Compiler.Coverage.SyntaxPreamble
import Midfall.Compiler.Coverage.SyntaxTemplate
import Midfall.Compiler.Optimized.Generate
import Midfall.Compiler.Coverage.Vm.Tree

/-! Structural obligations on the optimized block before combining it with the outer verifier. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d n : Nat}


/-- Nested helpers are closed and may not shadow a name in the outer template. -/
def optimizerScope : Ctx := ⟨[],[],[],main.used,false,false,false⟩

structure OptimizedScope (d : Direct.Build) (b : Body) : Prop where
  prime : Writes.Word d.layout.prime
  scope : region 63 [] optimizerScope b = true

structure OptimizedBlock (d : Direct.Build) (b : Body) : Prop extends OptimizedScope d b where
  memory : Access.Pcs b


end Midfall.CheckedGenerator.Coverage.Syntax.Typing
