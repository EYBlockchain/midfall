import Midfall.Compiler.Coverage.Pcs.Render

/-! Reverse Horner evaluation, factored into point references, barycentric numerators and one batch inversion per nonsingleton row. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

def rotPt (sets : IntermediateSets) (rot : Int) : String :=
  "rot_pt_" ++ toString ((rotations sets).idxOf rot)

def rotLocal (p : Nat × Int) : String :=
  "let rot_pt_" ++ toString p.1 ++ " := mload(add(ROT_POINTS_MPTR, "
    ++ hashHex (p.1 * wordBytes) ++ "))"

def difference (sets : IntermediateSets) (p : Nat × Int) : String :=
  let (j,point) := p
  let pt := rotPt sets point
  ("let dx_" ++ toString j ++ " := addmod(x3, sub(r, " ++ pt ++ "), r)")

def others (points : List Int) (j : Nat) :=
  (enumIdx points).filterMap fun (k, pointK) =>
    if k == j then none else some pointK

def factor (j : Nat) (pj pk : String) : String :=
  ("lbasis_" ++ toString j ++ " := mulmod(lbasis_" ++ toString j
    ++ ", addmod(" ++ pj ++ ", sub(r, " ++ pk ++ "), r), r)")

def basis (sets : IntermediateSets) (points : List Int) (p : Nat × Int) : Lines :=
  let (j,pointJ) := p
  let pj := rotPt sets pointJ
  let terms := (others points j).map fun k => factor j pj (rotPt sets k)
  (["let lbasis_" ++ toString j ++ " := 1"] ++ terms)

def term (setEvalOffsetWords j : Nat) : Lines :=
  let evJ := "mload(add(Q_EVAL_SET_MPTR, " ++ hashHex ((setEvalOffsetWords + j) * wordBytes) ++ "))"
  (["let term_" ++ toString j ++ " := mulmod(mulmod(" ++ evJ ++ ", dx_inv_" ++ toString j
    ++ ", r), lbasis_inv_" ++ toString j ++ ", r)",
    "eval := addmod(eval, sub(r, term_" ++ toString j ++ "), r)"])

def prefixWords (sets : IntermediateSets) (setIdx : Nat) :=
  ((sets.pointSets.take setIdx).map List.length).foldl (fun a b => a+b) 0

def row (sets : IntermediateSets) (setIdx : Nat) (points : List Int) : Lines :=
  let m := points.length
  let proofEval := "calldataload(add(Q_EVAL_CPTR, " ++ hashHex (setIdx * wordBytes) ++ "))"
  let setEvalOffsetWords := (sets.pointSets.take setIdx).map List.length
    |>.foldl (fun a b => a + b) 0
  let head := ["// --- set " ++ toString setIdx ++ " (cardinality " ++ toString m ++ ") ---", "{"]
  if m == 1 then
    let pt := rotPt sets (points.getD 0 0)
    let ev := "mload(add(Q_EVAL_SET_MPTR, " ++ hashHex (setEvalOffsetWords * wordBytes) ++ "))"
    (head ++ ["let dx0 := addmod(x3, sub(r, " ++ pt ++ "), r)",
      "let dx0_inv := scalar_inv(dx0)",
      "let eval := mulmod(addmod(" ++ proofEval ++ ", sub(r, " ++ ev ++ "), r), dx0_inv, r)",
      "f_eval := addmod(mulmod(f_eval, x2, r), eval, r)", "}"])
  else
    let dxLines := (enumIdx points).map (difference sets)
    let lbasisLines := (enumIdx points).map (basis sets points)
    let batchInputs := (List.range m).map (fun j => "dx_" ++ toString j)
      ++ (List.range m).map (fun j => "lbasis_" ++ toString j)
    let n := batchInputs.length
    let bpLines := ["let bp_0 := " ++ batchInputs.getD 0 ""]
      ++ ((enumIdx batchInputs).drop 1).map fun (i, inp) =>
          "let bp_" ++ toString i ++ " := mulmod(bp_" ++ toString (i - 1) ++ ", " ++ inp ++ ", r)"
    let invName : Nat → String := fun idx =>
      if idx < m then "dx_inv_" ++ toString idx else "lbasis_inv_" ++ toString (idx - m)
    let bqLines := ((List.range n).drop 1).reverse.flatMap fun i =>
      ["let " ++ invName i ++ " := mulmod(bq, bp_" ++ toString (i - 1) ++ ", r)",
       "bq := mulmod(bq, " ++ batchInputs.getD i "" ++ ", r)"]
    let denInvLines := ["let den_inv := dx_inv_0"]
      ++ ((List.range m).drop 1).map (fun j => "den_inv := mulmod(den_inv, dx_inv_" ++ toString j ++ ", r)")
    let termLines := (List.range m).map (term setEvalOffsetWords)
    (head ++ dxLines ++ lbasisLines.flatten ++ bpLines
      ++ ["let bq := scalar_inv(bp_" ++ toString (n - 1) ++ ")"] ++ bqLines
      ++ ["let " ++ invName 0 ++ " := bq"] ++ denInvLines
      ++ ["let eval := mulmod(" ++ proofEval ++ ", den_inv, r)"]
      ++ termLines.flatten
      ++ ["f_eval := addmod(mulmod(f_eval, x2, r), eval, r)", "}"])

def interpolate (sets : IntermediateSets) : Lines :=
  let nSets := sets.pointSets.length
  let rotPtRefs := (enumIdx (rotations sets)).map rotLocal
  let setBlocks := ((List.range nSets).reverse).map fun i => row sets i (sets.pointSets.getD i [])
  (["// f_eval via Horner over " ++ toString nSets ++ " reversed set(s)",
    "let x2 := mload(X2_MPTR)", "let x3 := mload(X3_MPTR)", "let f_eval := 0",
    "let Q_EVAL_CPTR := mload(Q_EVAL_CPTR_MPTR)"] ++ rotPtRefs ++ setBlocks.flatten
    ++ ["mstore(F_EVAL_MPTR, f_eval)"])

end Render

end Pcs




end Midfall.CheckedGenerator.Coverage
