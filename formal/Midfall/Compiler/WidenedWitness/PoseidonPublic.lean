import Midfall.Compiler.WidenedWitness.G2
import Midfall.Compiler.Backend.Poseidon.Input
import Midfall.Compiler.Ceremony.Input
import Midfall.Common.Json

/-! Exact F1 public setup frame. The released bytes contain no scalar.
The independent public test scalar is used to justify the point and its
negation, and the ordinary G2 reader checks the subgroup condition. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.F1

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance publicG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance publicG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

local syntax "parameterBytes%" str num : term
local syntax "parameterRaw%" : term
local syntax "parameterHints%" : term

private def parameter (k : String) (n : Nat) : Except String Bytes := do
  let j ← jParse (include_str "../../../fixtures/conformance/poseidon-testsrs/params.json")
  jHexBytes (← jString j k) n

open Lean in
local elab_rules : term
  | `(parameterBytes% $k:str $n:num) => do
    let .ok bs := parameter k.getString n.getNat | throwError "invalid test setup parameter {k}"
    return toExpr (bs.data.toList.map UInt8.toNat)
  | `(parameterRaw%) => do
    let .ok bs := parameter "s_g2_eip_hex" 256 | throwError "missing test G2 point"
    let some p := g2Of? bs | throwError "invalid test G2 point"
    return toExpr p
  | `(parameterHints%) => return toExpr (WidenedWitness.G2.advice request.sG2)

def scalarBytes : Bytes :=
  ⟨⟨(parameterBytes% "trapdoor_s_be_hex" 32 : List Nat).map Nat.toUInt8⟩⟩

def sBytes : Bytes := ⟨⟨(parameterBytes% "s_g2_eip_hex" 256 : List Nat).map Nat.toUInt8⟩⟩

def negSBytes : Bytes :=
  ⟨⟨(parameterBytes% "neg_s_g2_eip_hex" 256 : List Nat).map Nat.toUInt8⟩⟩

def sCoordinates : WidenedWitness.G2.Point := parameterRaw%

theorem scalar_bytes : natToBytesBE request.sG2.toAdd.val 32 = scalarBytes := by
  decide +kernel

theorem s_coordinates : (g2foldFrame request.sG2).1 = sCoordinates := by
  rw [WidenedWitness.G2.frame _ (parameterHints%)]
  decide +kernel

def publicPoint : Ceremony.Point :=
  ⟨sCoordinates,by rw [← s_coordinates]; exact Ceremony.readG2_point _⟩

theorem publicPoint_bytes : publicPoint.bytes = g2foldToEip request.sG2 :=
  congrArg g2PointBytes s_coordinates.symm

theorem parameter_bytes : publicPoint.bytes = sBytes ∧ publicPoint.neg = negSBytes := by
  decide +kernel

theorem exported : g2foldToEip request.sG2 = sBytes ∧ g2foldToEip request.sG2⁻¹ = negSBytes :=
  ⟨publicPoint_bytes.symm.trans parameter_bytes.1,
    (Ceremony.Point.neg_eq publicPoint_bytes).symm.trans parameter_bytes.2⟩

#assert_axioms scalar_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms s_coordinates [propext, Classical.choice, Quot.sound] native []
#assert_axioms publicPoint_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms parameter_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms exported [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.F1
