import Midfall.Compiler.Optimized.Generate

/-! The compact flag leaves the ordinary path intact. A nonempty matrix
candidate becomes exactly the same block inspected by `Optimized.verify`,
including the actual argument helper. A failed allocation selects the
existing emitter. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CompactDirect

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open YulSemantics.EVM
open Direct (Build num)
open Optimized


variable {b : Build} {cs : Source.Table} {fs : Block} {opts : Optimized.Options}
  {gen : Generated}

theorem ordinary (h : opts.compact = false) :
    Optimized.Emit.translate b cs fs opts =
      Optimized.Emit.generate b opts (Direct.Structured.closedFamilies cs fs) := by
  simp [Optimized.Emit.translate,h]

theorem selected (h : opts.compact = true)
    (ok : generate b opts (Optimized.Emit.argumentDecl b (Direct.Structured.closedFamilies cs fs)) =
      some gen) (nonempty : 0 < gen.convolutions) :
    Optimized.Emit.translate b cs fs opts = some ⟨gen.body,gen.stats⟩ := by
  simp [Optimized.Emit.translate,h,ok,nonempty,guard]

theorem fallback (h : opts.compact = true)
    (noneFound : prepare b opts = none) :
    Optimized.Emit.translate b cs fs opts =
      Optimized.Emit.generate b opts (Direct.Structured.closedFamilies cs fs) := by
  simp [Optimized.Emit.translate,h,generate,noneFound]

#assert_axioms ordinary [propext, Classical.choice, Quot.sound] native []
#assert_axioms selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms fallback [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.CompactDirect

