import Midfall.Compiler.Backend.Poseidon.Msm
import Midfall.Compiler.Backend.Poseidon.Evaluate

/-!
A candidate right-hand MSM for the two F1 calls. Its rows are computed
as hints from the native verifier. Each multiplication is verified here,
and correspondence to both preparations is checked separately.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1tableModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1tableModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

private def candidateRows : List Fast.Row :=
  match accelerated.val proof with
  | .ok (d,_) => Fast.rows d.right
  | .error _ => []

open Lean

local syntax "candidateRow%" num : term
local elab_rules : term
  | `(candidateRow% $i:num) => do
    let some row := candidateRows[i.getNat]? | throwError "missing row {i}"
    return toExpr (Fast.record row)

private def row0 := Fast.multiply (candidateRow% 0) (by decide +kernel)
private def row1 := Fast.multiply (candidateRow% 1) (by decide +kernel)
private def row2 := Fast.multiply (candidateRow% 2) (by decide +kernel)
private def row3 := Fast.multiply (candidateRow% 3) (by decide +kernel)
private def row4 := Fast.multiply (candidateRow% 4) (by decide +kernel)
private def row5 := Fast.multiply (candidateRow% 5) (by decide +kernel)
private def row6 := Fast.multiply (candidateRow% 6) (by decide +kernel)
private def row7 := Fast.multiply (candidateRow% 7) (by decide +kernel)
private def row8 := Fast.multiply (candidateRow% 8) (by decide +kernel)
private def row9 := Fast.multiply (candidateRow% 9) (by decide +kernel)
private def row10 := Fast.multiply (candidateRow% 10) (by decide +kernel)
private def row11 := Fast.multiply (candidateRow% 11) (by decide +kernel)
private def row12 := Fast.multiply (candidateRow% 12) (by decide +kernel)
private def row13 := Fast.multiply (candidateRow% 13) (by decide +kernel)
private def row14 := Fast.multiply (candidateRow% 14) (by decide +kernel)
private def row15 := Fast.multiply (candidateRow% 15) (by decide +kernel)
private def row16 := Fast.multiply (candidateRow% 16) (by decide +kernel)
private def row17 := Fast.multiply (candidateRow% 17) (by decide +kernel)
private def row18 := Fast.multiply (candidateRow% 18) (by decide +kernel)
private def row19 := Fast.multiply (candidateRow% 19) (by decide +kernel)
private def row20 := Fast.multiply (candidateRow% 20) (by decide +kernel)
private def row21 := Fast.multiply (candidateRow% 21) (by decide +kernel)
private def row22 := Fast.multiply (candidateRow% 22) (by decide +kernel)
private def row23 := Fast.multiply (candidateRow% 23) (by decide +kernel)
private def row24 := Fast.multiply (candidateRow% 24) (by decide +kernel)
private def row25 := Fast.multiply (candidateRow% 25) (by decide +kernel)
private def row26 := Fast.multiply (candidateRow% 26) (by decide +kernel)
private def row27 := Fast.multiply (candidateRow% 27) (by decide +kernel)
private def row28 := Fast.multiply (candidateRow% 28) (by decide +kernel)
private def row29 := Fast.multiply (candidateRow% 29) (by decide +kernel)
private def row30 := Fast.multiply (candidateRow% 30) (by decide +kernel)
private def row31 := Fast.multiply (candidateRow% 31) (by decide +kernel)
private def row32 := Fast.multiply (candidateRow% 32) (by decide +kernel)
private def row33 := Fast.multiply (candidateRow% 33) (by decide +kernel)
private def row34 := Fast.multiply (candidateRow% 34) (by decide +kernel)
private def row35 := Fast.multiply (candidateRow% 35) (by decide +kernel)
private def row36 := Fast.multiply (candidateRow% 36) (by decide +kernel)
private def row37 := Fast.multiply (candidateRow% 37) (by decide +kernel)
private def row38 := Fast.multiply (candidateRow% 38) (by decide +kernel)
private def row39 := Fast.multiply (candidateRow% 39) (by decide +kernel)
private def row40 := Fast.multiply (candidateRow% 40) (by decide +kernel)
private def row41 := Fast.multiply (candidateRow% 41) (by decide +kernel)
private def row42 := Fast.multiply (candidateRow% 42) (by decide +kernel)
private def row43 := Fast.multiply (candidateRow% 43) (by decide +kernel)
private def row44 := Fast.multiply (candidateRow% 44) (by decide +kernel)

def right : List Fast.Scaled :=
  [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9,
   row10, row11, row12, row13, row14, row15, row16, row17, row18, row19,
   row20, row21, row22, row23, row24, row25, row26, row27, row28, row29,
   row30, row31, row32, row33, row34, row35, row36, row37, row38, row39,
   row40, row41, row42, row43, row44]

private def blank : Fast.Scaled :=
  Fast.multiply ((row43.row.1,(0,0)),(0,0),[]) (by decide +kernel)

def revised : List Fast.Scaled := right.set 43 blank

#assert_axioms right [propext, Classical.choice, Quot.sound] native []


local syntax "rightSums%" : term
local syntax "revisedSums%" : term
local syntax "leftScale%" : term
local elab_rules : term
  | `(rightSums%) => return toExpr (Fast.recordSum right)
  | `(revisedSums%) => return toExpr (Fast.recordSum revised)
  | `(leftScale%) => return toExpr (Fast.advice trapdoor.val (g1zPair point_20))

def sums : List Nat := rightSums%
def sums' : List Nat := revisedSums%
def leftScale : Fast.Advice := leftScale%

def equation (p : G₁z) (xs : List Fast.Scaled) (a : List Nat) (v : Fast.Advice) : Prop :=
  Fast.mul trapdoor.val (g1zPair p) v = Fast.sum (xs.map Fast.Scaled.value) a

theorem positive : equation point_20 right sums leftScale := by
  unfold equation
  decide +kernel

theorem negative : ¬equation 1 revised sums' [] := by
  unfold equation
  decide +kernel

#assert_axioms positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms negative [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
