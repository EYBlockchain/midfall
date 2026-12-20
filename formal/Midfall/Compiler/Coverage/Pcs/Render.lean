import Midfall.Compiler.Coverage.Pcs.Requirements

/-! PCS block projections for the rotation walk, x1 powers, per-set evaluations and final two-point frame. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

abbrev Lines := List String
abbrev Grouping := List (List CommitmentEntry)

def rotations (sets : IntermediateSets) := btreeSetFromList intCmp (sets.pointSets.flatMap id)
def powerCount (bySet : Grouping) := (bySet.map List.length).foldl max 0

def walk (distinctRotations : List Int) : Lines :=
  let maxRot := intMaxOr 0 distinctRotations
  let minRot := intMinOr 0 distinctRotations
  let storeRot : Int → Option String := fun rot =>
    (distinctRotations.findIdx? fun r => r == rot).map fun idx =>
      "mstore(add(ROT_POINTS_MPTR, " ++ hashHex (idx * wordBytes)
        ++ "), x_pow_of_omega)"
  let b1Head := ["// " ++ toString distinctRotations.length ++ " distinct rotation(s)",
    "let x := mload(X_MPTR)", "let omega := mload(OMEGA_MPTR)",
    "let omega_inv := mload(OMEGA_INV_MPTR)", "let x_pow_of_omega := x"]
    ++ (storeRot 0).toList
  let b1Fwd := (intRangeInclusive 1 maxRot).flatMap fun rot =>
    ["x_pow_of_omega := mulmod(x_pow_of_omega, omega, r)"] ++ (storeRot rot).toList
  let b1Back := if minRot < 0
    then ["x_pow_of_omega := x"]
      ++ (intRange minRot 0).reverse.flatMap fun rot =>
        ["x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)"] ++ (storeRot rot).toList
    else []
  b1Head ++ b1Fwd ++ b1Back

def powers (nbX1Powers : Nat) (truncatedChallenges : Bool) : Lines :=
  ["// pre-compute " ++ toString nbX1Powers ++ " x1 power(s)",
      "let x1 := mload(X1_MPTR)", "mstore(X1_POWERS_MPTR, 1)"]
      ++ (if nbX1Powers > 1 then
            ["let acc := 1", "let p := X1_POWERS_MPTR",
             "for { let i := 0 } lt(i, " ++ hashHex (nbX1Powers - 1) ++ ") { i := add(i, 1) } {",
             "    p := add(p, " ++ hashHex wordBytes ++ ")",
             "    acc := mulmod(acc, x1, r)"]
            ++ [if truncatedChallenges
                  then "    mstore(p, and(acc, " ++ truncMask128 ++ "))"
                  else "    mstore(p, acc)"]
            ++ ["}"]
          else [])

def evaluation (sets : IntermediateSets) (evalSrcTableMptr setIdx : Nat)
    (commitmentsInSet : List CommitmentEntry) (first : CommitmentEntry) : Lines :=
  let m := commitmentsInSet.length
  let commitmentTerms := (commitmentsInSet.filter fun c =>
    ! ecPointBeq c.comm g1Identity).length
  let nRot := first.evals.length
  let setEvalOffsetWords := (sets.pointSets.take setIdx).map List.length
    |>.foldl (fun a b => a + b) 0
  let seeds := (enumIdx first.evals).map fun (k, ev) =>
    "let q_eval_set_" ++ toString k ++ " := " ++ wordKey ev
  let persist := (List.range nRot).map fun k =>
    "mstore(add(Q_EVAL_SET_MPTR, " ++ hashHex ((setEvalOffsetWords + k) * wordBytes)
      ++ "), q_eval_set_" ++ toString k ++ ")"
  if qEvalStrategy commitmentsInSet == QEvalStrategy.rolled then
    let stage := (enumIdx commitmentsInSet).flatMap fun (i, c) =>
      (enumIdx c.evals).map fun (k, ev) =>
        "mstore(" ++ hashHex (evalSrcTableMptr + (i * nRot + k) * wordBytes) ++ ", "
          ++ printPtr ev.ptr.value ++ ")"
    let nRotStride := nRot * wordBytes
    let body := (List.range nRot).map fun k =>
      if k == 0 then
        "    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)"
      else
        "    q_eval_set_" ++ toString k ++ " := addmod(q_eval_set_" ++ toString k
          ++ ", mulmod(mload(mload(add(eval_p, " ++ hashHex (k * wordBytes)
          ++ "))), pow, r), r)"
    (["// q_eval_set[" ++ toString setIdx ++ "]: " ++ toString m
        ++ " evaluation term(s), " ++ toString commitmentTerms
        ++ " commitment term(s) (rolled, m>=" ++ toString qEvalRollThreshold ++ ")",
        "// stage per-(commit, rotation) eval source addresses"] ++ stage ++ seeds
      ++ ["let pow_p := add(X1_POWERS_MPTR, " ++ hashHex wordBytes ++ ")",
          "let eval_p := add(" ++ hashHex evalSrcTableMptr ++ ", " ++ hashHex nRotStride ++ ")",
          "for { let i := 1 } lt(i, " ++ hashHex m ++ ") { i := add(i, 1) } {",
          "    let pow := mload(pow_p)"] ++ body
      ++ ["    pow_p := add(pow_p, " ++ hashHex wordBytes ++ ")",
          "    eval_p := add(eval_p, " ++ hashHex nRotStride ++ ")", "}"] ++ persist)
  else
    let folds := ((enumIdx commitmentsInSet).drop 1).flatMap fun (i, c) =>
      let x1Pow := "mload(add(X1_POWERS_MPTR, " ++ hashHex (i * wordBytes) ++ "))"
      (enumIdx c.evals).map fun (k, ev) =>
        "q_eval_set_" ++ toString k ++ " := addmod(q_eval_set_" ++ toString k
          ++ ", mulmod(" ++ wordKey ev ++ ", " ++ x1Pow ++ ", r), r)"
    (["// q_eval_set[" ++ toString setIdx ++ "]: " ++ toString m
        ++ " evaluation term(s), " ++ toString commitmentTerms
        ++ " commitment term(s)"] ++ seeds ++ folds ++ persist)

def evaluationAt (sets : IntermediateSets) (base : Nat) :
    Nat × List CommitmentEntry → Lines
  | (_,[]) => []
  | (i,c::cs) => evaluation sets base i (c::cs) c

def pair (memory : VerifierMemoryLayout) : Lines :=
  let scratch := memory.pcsPairingScratchMptr
  let scratchG1B := scratch + g1Bytes
  let scratchG1AddScalar := scratch + g1AddInputBytes
  ["// Scale z*pi - vG before the final pairing check",
   "// pairing inputs (LHS = pi; RHS = final_com - v*G + x3*pi)",
   "mcopy(PAIRING_LHS_MPTR, PI_MPTR, " ++ hashHex g1Bytes ++ ")",
   "mcopy(" ++ hashHex scratch ++ ", G1_BASE_MPTR, " ++ hashHex g1Bytes ++ ")",
   "mstore(" ++ hashHex scratchG1B ++ ", addmod(0, sub(r, mload(V_MPTR)), r))",
   "if success {",
   "    success := staticcall(G1MSM_GAS_1PAIR, 0x0c, " ++ hashHex scratch ++ ", "
     ++ hashHex g1MsmPairBytes ++ ", " ++ hashHex scratch ++ ", " ++ hashHex g1Bytes ++ ")",
   "    success := and(success, eq(returndatasize(), " ++ hashHex g1Bytes ++ "))",
   "}",
   "mcopy(" ++ hashHex scratchG1B ++ ", FINAL_COM_MPTR, " ++ hashHex g1Bytes ++ ")",
   "if success {",
   "    success := staticcall(G1ADD_GAS, 0x0b, " ++ hashHex scratch ++ ", "
     ++ hashHex g1AddInputBytes ++ ", " ++ hashHex scratch ++ ", " ++ hashHex g1Bytes ++ ")",
   "    success := and(success, eq(returndatasize(), " ++ hashHex g1Bytes ++ "))",
   "}",
   "mcopy(" ++ hashHex scratchG1B ++ ", PI_MPTR, " ++ hashHex g1Bytes ++ ")",
   "mstore(" ++ hashHex scratchG1AddScalar ++ ", mload(X3_MPTR))",
   "if success {",
   "    success := staticcall(G1MSM_GAS_1PAIR, 0x0c, " ++ hashHex scratchG1B ++ ", "
     ++ hashHex g1MsmPairBytes ++ ", " ++ hashHex scratchG1B ++ ", " ++ hashHex g1Bytes ++ ")",
   "    success := and(success, eq(returndatasize(), " ++ hashHex g1Bytes ++ "))",
   "}",
   "if success {",
   "    success := staticcall(G1ADD_GAS, 0x0b, " ++ hashHex scratch ++ ", "
     ++ hashHex g1AddInputBytes ++ ", " ++ hashHex scratch ++ ", " ++ hashHex g1Bytes ++ ")",
   "    success := and(success, eq(returndatasize(), " ++ hashHex g1Bytes ++ "))",
   "}",
   "mcopy(PAIRING_RHS_MPTR, " ++ hashHex scratch ++ ", " ++ hashHex g1Bytes ++ ")"]

end Render

end Pcs




end Midfall.CheckedGenerator.Coverage
