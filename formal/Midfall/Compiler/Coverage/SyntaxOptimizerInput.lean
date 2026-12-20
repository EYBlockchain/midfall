import Midfall.Compiler.Coverage.SyntaxOptimized
import Midfall.Compiler.Coverage.Vm.Weighted
import Midfall.Compiler.Coverage.Vm.Rows

/-! The literal and optimized lowerings share the same storage and expression bounds.
The extra strict bound keeps the end address materialized by the compact loop representable. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access

open Midfall Midfall.Lowering
open Direct (Build Write)
open Source (Body)

structure OptimizerInput (d : Build) (fs : Body) : Prop where
  addresses : Writes.Printed d.layout d.gs
  y : Writes.Word d.yp
  output : Writes.Word d.dest
  high : d.layout.stack < 2^256
  selectors : d.layout.columns.length ≤ 128
  powers : d.layout.count ≤ 32768
  mass : Qvm.weightRows d.gs ≤ 32768
  families : ∃ ws : List Write, fs = ws.map Write.emit ∧ Writes.Valid 402 ws

end Midfall.CheckedGenerator.Coverage.Syntax.Access
