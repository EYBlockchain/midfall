import Midfall.Compiler.Coverage.Vm.TwoLeafOuter

/-! The four public statement words and the exact twelve-word accumulator suffix of both two-leaf calls. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Lean Backend.F1

local syntax "carriedPoint%" num num : term
local elab_rules : term
  | `(carriedPoint% $b:num $side:num) => do
    let pick := if side.getNat = 0 then carriedLeft else carriedRight
    let p := pick (b.getNat = 1)
    return toExpr (p,Fast.advice blsR p)

def leftPoint : Bool → G₁z
  | true => Fast.checked (carriedPoint% 1 0) (by decide +kernel)
  | false => Fast.checked (carriedPoint% 0 0) (by decide +kernel)

def rightPoint : Bool → G₁z
  | true => Fast.checked (carriedPoint% 1 1) (by decide +kernel)
  | false => Fast.checked (carriedPoint% 0 1) (by decide +kernel)

theorem carried_coords (b : Bool) :
    g1zPair (leftPoint b) = carriedLeft b ∧ g1zPair (rightPoint b) = carriedRight b := by
  cases b <;> decide +kernel

theorem nonidentity (b : Bool) :
    leftPoint b ≠ 1 ∧ rightPoint b ≠ 1 ∧ leftPoint b ≠ rightPoint b := by
  have ⟨hl,hr⟩ := carried_coords b
  have hs : carriedLeft b ≠ g1zPair 1 ∧ carriedRight b ≠ g1zPair 1 ∧
      carriedLeft b ≠ carriedRight b := by cases b <;> decide +kernel
  rw [← hl,← hr] at hs
  exact ⟨mt (congrArg g1zPair) hs.1,mt (congrArg g1zPair) hs.2.1,mt (congrArg g1zPair) hs.2.2⟩

def carried (b : Bool) : KzgAcc (Fr r) G₁z G2fold G₁z :=
  { lhs := { bases := #[leftPoint b], scalars := #[1], fixedBaseScalars := #[] }
    rhs := { bases := #[rightPoint b], scalars := #[1], fixedBaseScalars := #[] } }

def enc := Generator.AccumulatorEncoding.new 4 7 56

def statement (b : Bool) : Array Word256 := ((instances b).map frWord).extract 0 4

theorem instanceShape (b : Bool) :
    (instances b).size = 16 ∧ (statement b).size = enc.offset ∧
    (instances b).map frWord = statement b ++ encodeAccInstances (toExec enc) g1CodecC (carried b) := by
  cases b <;> decide +kernel

theorem decoded (b : Bool) :
    decodeAcc (p := r) (toExec enc) g1CodecC #[] ((instances b).map frWord) = some (carried b) := by
  rw [(instanceShape b).2.2]
  exact decodeAcc_encode_noNeg (p := r) (G₂ := G2fold) (Gₜ := G₁z)
    (by decide) enc rfl (by decide) g1CodecC Backend.codec.toG1CodecLaws
    (leftPoint b) (rightPoint b) 1 1 #[] (by simp [namesAscending]) #[] rfl
    (statement b) (instanceShape b).2.1 (by simp)

#assert_axioms carried_coords [propext, Classical.choice, Quot.sound] native []
#assert_axioms nonidentity [propext, Classical.choice, Quot.sound] native []
#assert_axioms instanceShape [propext, Classical.choice, Quot.sound] native []
#assert_axioms decoded [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
