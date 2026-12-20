import Midfall.Compiler.Backend.Poseidon.Group
import Midfall.Compiler.Backend.Poseidon.Key

/-!
The complete ordered Lagrange setup for the public F1 test scalar.
Every coordinate is certified as the corresponding scalar action on G1.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1basisModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1basisModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

def lagrangeAt (i : Nat) : Fr r :=
  let coeff := (trapdoor ^ domain.n - 1) * domain.barycentricWeight
  let z := domain.omega ^ i
  coeff * z / (trapdoor - z)

structure Entry where
  index : Nat
  point : G₁z
  law : point = gsmul (lagrangeAt index) g1zGen

def certify (i : Nat) (v : Fast.Pair × Fast.Advice)
    (h : Fast.mul (lagrangeAt i).val (g1zPair g1zGen) v.2 = v.1) : Entry :=
  ⟨i,Fast.action g1zGen (lagrangeAt i) v h, Fast.action_eq _ _ _ _⟩

open Lean

local syntax "basisPoint%" num : term
local elab_rules : term
  | `(basisPoint% $i:num) => do
    return toExpr (Fast.recording (lagrangeAt i.getNat) g1zGen)

private def e0 : Entry := certify 0 (basisPoint% 0) (by decide +kernel)
private def e1 : Entry := certify 1 (basisPoint% 1) (by decide +kernel)
private def e2 : Entry := certify 2 (basisPoint% 2) (by decide +kernel)
private def e3 : Entry := certify 3 (basisPoint% 3) (by decide +kernel)
private def e4 : Entry := certify 4 (basisPoint% 4) (by decide +kernel)
private def e5 : Entry := certify 5 (basisPoint% 5) (by decide +kernel)
private def e6 : Entry := certify 6 (basisPoint% 6) (by decide +kernel)
private def e7 : Entry := certify 7 (basisPoint% 7) (by decide +kernel)
private def e8 : Entry := certify 8 (basisPoint% 8) (by decide +kernel)
private def e9 : Entry := certify 9 (basisPoint% 9) (by decide +kernel)
private def e10 : Entry := certify 10 (basisPoint% 10) (by decide +kernel)
private def e11 : Entry := certify 11 (basisPoint% 11) (by decide +kernel)
private def e12 : Entry := certify 12 (basisPoint% 12) (by decide +kernel)
private def e13 : Entry := certify 13 (basisPoint% 13) (by decide +kernel)
private def e14 : Entry := certify 14 (basisPoint% 14) (by decide +kernel)
private def e15 : Entry := certify 15 (basisPoint% 15) (by decide +kernel)
private def e16 : Entry := certify 16 (basisPoint% 16) (by decide +kernel)
private def e17 : Entry := certify 17 (basisPoint% 17) (by decide +kernel)
private def e18 : Entry := certify 18 (basisPoint% 18) (by decide +kernel)
private def e19 : Entry := certify 19 (basisPoint% 19) (by decide +kernel)
private def e20 : Entry := certify 20 (basisPoint% 20) (by decide +kernel)
private def e21 : Entry := certify 21 (basisPoint% 21) (by decide +kernel)
private def e22 : Entry := certify 22 (basisPoint% 22) (by decide +kernel)
private def e23 : Entry := certify 23 (basisPoint% 23) (by decide +kernel)
private def e24 : Entry := certify 24 (basisPoint% 24) (by decide +kernel)
private def e25 : Entry := certify 25 (basisPoint% 25) (by decide +kernel)
private def e26 : Entry := certify 26 (basisPoint% 26) (by decide +kernel)
private def e27 : Entry := certify 27 (basisPoint% 27) (by decide +kernel)
private def e28 : Entry := certify 28 (basisPoint% 28) (by decide +kernel)
private def e29 : Entry := certify 29 (basisPoint% 29) (by decide +kernel)
private def e30 : Entry := certify 30 (basisPoint% 30) (by decide +kernel)
private def e31 : Entry := certify 31 (basisPoint% 31) (by decide +kernel)
private def e32 : Entry := certify 32 (basisPoint% 32) (by decide +kernel)
private def e33 : Entry := certify 33 (basisPoint% 33) (by decide +kernel)
private def e34 : Entry := certify 34 (basisPoint% 34) (by decide +kernel)
private def e35 : Entry := certify 35 (basisPoint% 35) (by decide +kernel)
private def e36 : Entry := certify 36 (basisPoint% 36) (by decide +kernel)
private def e37 : Entry := certify 37 (basisPoint% 37) (by decide +kernel)
private def e38 : Entry := certify 38 (basisPoint% 38) (by decide +kernel)
private def e39 : Entry := certify 39 (basisPoint% 39) (by decide +kernel)
private def e40 : Entry := certify 40 (basisPoint% 40) (by decide +kernel)
private def e41 : Entry := certify 41 (basisPoint% 41) (by decide +kernel)
private def e42 : Entry := certify 42 (basisPoint% 42) (by decide +kernel)
private def e43 : Entry := certify 43 (basisPoint% 43) (by decide +kernel)
private def e44 : Entry := certify 44 (basisPoint% 44) (by decide +kernel)
private def e45 : Entry := certify 45 (basisPoint% 45) (by decide +kernel)
private def e46 : Entry := certify 46 (basisPoint% 46) (by decide +kernel)
private def e47 : Entry := certify 47 (basisPoint% 47) (by decide +kernel)
private def e48 : Entry := certify 48 (basisPoint% 48) (by decide +kernel)
private def e49 : Entry := certify 49 (basisPoint% 49) (by decide +kernel)
private def e50 : Entry := certify 50 (basisPoint% 50) (by decide +kernel)
private def e51 : Entry := certify 51 (basisPoint% 51) (by decide +kernel)
private def e52 : Entry := certify 52 (basisPoint% 52) (by decide +kernel)
private def e53 : Entry := certify 53 (basisPoint% 53) (by decide +kernel)
private def e54 : Entry := certify 54 (basisPoint% 54) (by decide +kernel)
private def e55 : Entry := certify 55 (basisPoint% 55) (by decide +kernel)
private def e56 : Entry := certify 56 (basisPoint% 56) (by decide +kernel)
private def e57 : Entry := certify 57 (basisPoint% 57) (by decide +kernel)
private def e58 : Entry := certify 58 (basisPoint% 58) (by decide +kernel)
private def e59 : Entry := certify 59 (basisPoint% 59) (by decide +kernel)
private def e60 : Entry := certify 60 (basisPoint% 60) (by decide +kernel)
private def e61 : Entry := certify 61 (basisPoint% 61) (by decide +kernel)
private def e62 : Entry := certify 62 (basisPoint% 62) (by decide +kernel)
private def e63 : Entry := certify 63 (basisPoint% 63) (by decide +kernel)

private def es : List Entry :=
  [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
   e10, e11, e12, e13, e14, e15, e16, e17, e18, e19,
   e20, e21, e22, e23, e24, e25, e26, e27, e28, e29,
   e30, e31, e32, e33, e34, e35, e36, e37, e38, e39,
   e40, e41, e42, e43, e44, e45, e46, e47, e48, e49,
   e50, e51, e52, e53, e54, e55, e56, e57, e58, e59,
   e60, e61, e62, e63]

def basis := es.map Entry.point

theorem basis_eq :
    basis = (List.range domain.n).map (fun i => gsmul (lagrangeAt i) g1zGen) := by
  have hi : es.map Entry.index = List.range domain.n := by decide +kernel
  rw [basis,← hi,List.map_map]
  exact List.map_congr_left (fun _ _ => Entry.law _)

#assert_axioms basis_eq [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
