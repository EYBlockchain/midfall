import Midfall.Compiler.Coverage.Vm.TwoLeafParse

/-! Reify the independently exported constraints and evaluation domain as Lean data. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM

open Lean

def scalar (n : Nat) : Fr r := (n : Fr r)
local instance : ToExpr (Fr r) where
  toTypeExpr := mkApp (mkConst ``ZMod) (mkConst ``Midfall.Assumptions.r)
  toExpr x := mkApp (mkConst ``scalar) (toExpr x.val)

local syntax "twoLeafDescription%" : term
local elab_rules : term
  | `(twoLeafDescription%) => do
    let .ok d := Export.parseSystem | throwError "could not read public test circuit"
    return toExpr (d.system,d.domain,d.transcript,d.witness)

def captured : ConstraintSystem (Fr r) × EvaluationDomain (Fr r) × Nat × Nat :=
  twoLeafDescription%

def system := captured.1
def domain := captured.2.1
def transcript : Fr r := (captured.2.2.1 : Fr r)

/-- The setup scalar is public by construction in this test vector. -/
def testScalar : Fr r := (captured.2.2.2 : Fr r)

theorem sizes :
    domain.k = 20 ∧ domain.n = 1048576 ∧ system.numInstanceColumns = 2 ∧
    system.numAdviceColumns = 15 ∧ system.numFixedColumns = 27 ∧
    system.permutation.columns.size = 18 ∧ system.gates.size = 11 ∧
    system.lookups.size = 2 ∧ system.trashcans.size = 1 := by decide +kernel

theorem exported_field :
    domain.omega.val = 0x03e1c54bcb947035a57a6e07cb98de4a2f69e02d265e09d9fece7e0e39898d4b ∧
    domain.omegaInv.val = 0x6c39442eade0092768ac033fa6f608750624a1bb17dbc026ef97c3573a28fc8c ∧
    transcript.val = 0x6fef609b88a9184d226d6f5e9cbd462895e110f445e28ee6bedc3ac2a0225ba5 ∧
    testScalar.val = 0x030046042aec24038b6b29e71ebca59dba2a66c1fcd6a3e86a1a9f331ebf38fb := by decide +kernel

#assert_axioms sizes [propext, Classical.choice, Quot.sound] native []
#assert_axioms exported_field [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
