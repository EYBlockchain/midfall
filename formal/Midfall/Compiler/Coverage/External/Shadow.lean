import Midfall.Compiler.Evaluator.Certificate

/-! Separate public program bytes from field values for a standalone evaluator invocation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified

namespace External

open Vm.Execution (Context inputFields windows usePow allowance execute)
open Evaluator (stream compactModel core)
open Direct.Structured (Bindings)

/-- For progress the evaluator can rely on exactly the words it guards.
All other VK reads are field operands, including the coefficient table. -/
def shadow (o : CertOut) (B : Bindings) (a : PlannedQuotient) : Context :=
  let l := o.out.plan
  let u := stream l a
  let w := windows l a
  ⟨usePow (compactModel o a),
    inputFields l B ++ (w.filter fun e => decide (¬u.Inside e.1)).map
      (fun e => (e.1, Vm.Term.lit e.2.toNat)),
    w.filter fun e => decide (u.Inside e.1)⟩

def Replayable (o : CertOut) (B : Bindings) (a : PlannedQuotient) : Prop :=
  ∃ ws, execute (shadow o B a) (allowance 1024 (compactModel o a) a)
      ⟨[],[]⟩ (.stmts (core o a)) = some ⟨[],ws⟩ ∧
    Vm.Execution.Safe o.out.plan B ws

end External




end Midfall.CheckedGenerator.Coverage
