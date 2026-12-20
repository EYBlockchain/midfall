import Midfall.Compiler.Coverage.Vm.TwoLeafSystem
import Midfall.Compiler.Coverage.Vm.TwoLeafInnerExport

/-! Read the leaf evaluation domain and verify that the rest of the circuit metadata is shared with the outer key. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM

open Lean Midfall.Conformance Midfall.Instances.PoseidonFixture

private def commonFields (v : Json) : Json :=
  ["k", "n", "extended_k", "nb_public_inputs", "transcript_repr_be_hex",
    "omega_be_hex", "omega_inv_be_hex", "fixed_commitments_compressed_hex",
    "permutation_commitments_compressed_hex"].foldl (fun w k => w.setObjVal! k .null) v

private def description : Except String (EvaluationDomain (Fr r) × Nat) := do
  let v ← jParse keyText
  let w ← jParse Export.keyText
  let info ← parseVk v
  let .ok d := EvaluationDomain.new Release.Pinned.field info.csDegree info.k
    | throw "invalid leaf domain"
  unless commonFields v == commonFields w && info.k == 19 && info.n == d.n &&
      info.nbPublicInputs == 61 && info.csDegree == 5 && (← jNat v "extended_k") == 21 &&
      d.omega.val == bytesToNatBE (← jHexFixed v "omega_be_hex" 32) &&
      d.omegaInv.val == bytesToNatBE (← jHexFixed v "omega_inv_be_hex" 32) &&
      info.transcriptRepr.size == 32 && bytesToNatBE info.transcriptRepr < r do
    throw "incompatible leaf key"
  return (d,bytesToNatBE info.transcriptRepr)

local instance : ToExpr (Fr r) where
  toTypeExpr := mkApp (mkConst ``ZMod) (mkConst ``Midfall.Assumptions.r)
  toExpr x := mkApp (mkConst ``scalar) (toExpr x.val)

local syntax "twoLeafInnerDescription%" : term
local elab_rules : term
  | `(twoLeafInnerDescription%) => do
    let .ok d := description | throwError "could not read public test leaf description"
    return toExpr d

def captured : EvaluationDomain (Fr r) × Nat := twoLeafInnerDescription%
def domain := captured.1
def transcript : Fr r := (captured.2 : Fr r)

theorem exported_field :
    domain.k = 19 ∧ domain.n = 524288 ∧
    domain.omega.val = 0x520e587a724a6955df625e80d0adef90ad8e16e84419c750194e8c62ecb38d9d ∧
    domain.omegaInv.val = 0x059d12338029659fa0e839716ec64c880d93401ca14e79b499196be30704893a ∧
    transcript.val = 0x2ee3e4d1a910e08e6a52451578f5b57ec81442a91306ec5a39f3e54e7e853a5a := by decide +kernel

#assert_axioms exported_field [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf
