import Midfall.Compiler.Coverage.Pcs.Interpolation

/-! Fused final MSM emission and its individual limb, selector, commitment and point-set steps. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

abbrev Cursor := Nat × Lines

/-- Both emitters use the same cursor, coefficient walk and commitment expansion.
The diagnostic trace uses the individual set's scalars and a separate scratch area. -/
structure Pass where
  base : Nat
  scalar : Nat → Nat → String
  query : Nat → Nat → Nat → String
  current : Nat → Nat → Nat → String
  advance : String → String
  scale : String → String → String
  fault : String

def tracePass (memory : VerifierMemoryLayout) : Pass where
  base := memory.pcsQComTraceScratchMptr
  scalar := fun _ i => if i == 0 then "1"
    else "mload(add(X1_POWERS_MPTR, " ++ hashHex (i * wordBytes) ++ "))"
  query := fun j i _ => "q_com_lin_query_scalar_" ++ toString j ++ "_" ++ toString i
  current := fun j i _ => "q_com_lin_cur_scalar_" ++ toString j ++ "_" ++ toString i
  advance := fun name => name ++ " := mulmod(" ++ name ++ ", mload(QUOTIENT_MPTR), r)"
  scale := fun name q => "let " ++ name ++ " := mulmod(" ++ q
    ++ ", mload(add(QUOTIENT_MPTR, " ++ hashHex wordBytes ++ ")), r)"
  fault := "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1376"

def finalPass (memory : VerifierMemoryLayout) : Pass where
  base := memory.pcsFinalMsmScratchMptr
  scalar := fun setIdx commitmentIdx =>
    let x1Pow := if commitmentIdx == 0 then "1"
      else "mload(add(X1_POWERS_MPTR, " ++ hashHex (commitmentIdx * wordBytes) ++ "))"
    if setIdx == 0 then x1Pow
    else if commitmentIdx == 0 then "x4_pow_" ++ toString setIdx
    else "mulmod(" ++ x1Pow ++ ", x4_pow_" ++ toString setIdx ++ ", r)"
  query := fun _ _ k => "lin_query_scalar_" ++ toString k
  current := fun _ _ k => "lin_cur_scalar_" ++ toString k
  advance := fun name => name ++ " := mulmod(" ++ name ++ ", lin_x_split, r)"
  scale := fun name q => "let " ++ name ++ " := mulmod(" ++ q ++ ", lin_one_minus_x_n, r)"
  fault := "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1788"

def limb (meta_ : ConstraintSystemMeta) (p : Pass) (linCurVar : String)
    (st2 : Cursor) (qIdx : Nat) : Cursor :=
  let pairBase := p.base + st2.1 * g1MsmPairBytes
  let mut1 := ["mcopy(" ++ hashHex pairBase
      ++ ", add(QUOTIENT_LIMB_COMMS_MPTR_BASE, " ++ hashHex (qIdx * g1Bytes)
      ++ "), " ++ hashHex g1Bytes ++ ")",
    "mstore(" ++ hashHex (pairBase + g1Bytes) ++ ", " ++ linCurVar ++ ")"]
  if qIdx + 1 != meta_.numQuotients then
    (st2.1+1,st2.2 ++ mut1 ++ [p.advance linCurVar])
  else (st2.1+1,st2.2 ++ mut1)

def selector (p : Pass) (linQueryVar : String) (st2 : Cursor) (selIdx : Nat)
    (fixed : EcPoint) : Cursor :=
  let pairBase := p.base + st2.1 * g1MsmPairBytes
  let selectorScalar := "mload(add(SELECTOR_ACC_MPTR, "
    ++ hashHex (selIdx * wordBytes) ++ "))"
  (st2.1 + 1, st2.2 ++ ["mcopy(" ++ hashHex pairBase ++ ", "
      ++ printPtr fixed.base.value ++ ", " ++ hashHex g1Bytes ++ ")",
    "mstore(" ++ hashHex (pairBase + g1Bytes) ++ ", mulmod(" ++ linQueryVar
      ++ ", " ++ selectorScalar ++ ", r))"])

def selected (dat : Data) (p : Pass) (linQueryVar : String)
    (st2 : Cursor) (s : Nat × Nat) : Cursor :=
  selector p linQueryVar st2 s.1 (dat.fixedComms.getD s.2 g1Identity)

def step (meta_ : ConstraintSystemMeta) (dat : Data) (p : Pass) (j : Nat)
    (st : Cursor) (c : Nat × CommitmentEntry) : Cursor :=
  if ecPointBeq c.2.comm g1Identity then st
  else
    let pairIdx := st.1
    let acc := st.2
    let scalar := p.scalar j c.1
    if ecPointBeq c.2.comm (linearizationComm dat) then
      let linQueryVar := p.query j c.1 pairIdx
      let linCurVar := p.current j c.1 pairIdx
      let limbLines := (List.range meta_.numQuotients).foldl (limb meta_ p linCurVar) (pairIdx,[])
      let selLines := (enumIdx meta_.simpleSelectorCols).foldl (selected dat p linQueryVar)
        (limbLines.1,[])
      (selLines.1,acc ++ ["let " ++ linQueryVar ++ " := " ++ scalar,
        p.scale linCurVar linQueryVar] ++ limbLines.2 ++ selLines.2)
    else
      let pairBase := p.base + pairIdx * g1MsmPairBytes
      (pairIdx + 1, acc ++ ["mcopy(" ++ hashHex pairBase ++ ", "
            ++ printPtr c.2.comm.base.value ++ ", " ++ hashHex g1Bytes ++ ")",
          "mstore(" ++ hashHex (pairBase + g1Bytes) ++ ", " ++ scalar ++ ")"])

def group (m : ConstraintSystemMeta) (d : Data) (p : Pass)
    (acc : Cursor) (row : Nat × List CommitmentEntry) :=
  (enumIdx row.2).foldl (step m d p row.1) acc

def materialize (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout) (bs : Grouping) :=
  (enumIdx bs).foldl (group m d (finalPass w)) (0,[])

def result (meta_ : ConstraintSystemMeta) (dat : Data) (memory : VerifierMemoryLayout)
    (bySet : Grouping) (truncatedChallenges : Bool) (nSets : Nat) (pairs : Cursor) : Lines :=
  let shape := finalMsmShape meta_ dat bySet
  let finalMsmTerms := shape.terms
  let finalMsmLen := shape.inputBytes
  let finalMsmScratch := memory.pcsFinalMsmScratchMptr
  let head := ["// build final_com and v (KZG single-opening proof, fused MSM)",
    "// final MSM input length from circuit/VK shape: " ++ toString finalMsmTerms
      ++ " term(s)",
    "let x4 := mload(X4_MPTR)", "let lin_x_split := mload(QUOTIENT_MPTR)",
    "let lin_one_minus_x_n := mload(add(QUOTIENT_MPTR, " ++ hashHex wordBytes ++ "))",
    "let Q_EVAL_CPTR := mload(Q_EVAL_CPTR_MPTR)"]
  let x4Lines := (if truncatedChallenges then ["let x4_pow_full := 1"]
      else ["let x4_pow_0 := 1"])
    ++ (List.range nSets).flatMap fun k =>
      let s := k + 1
      if truncatedChallenges then
        ["x4_pow_full := mulmod(x4_pow_full, x4, r)",
         "let x4_pow_" ++ toString s ++ " := and(x4_pow_full, " ++ truncMask128 ++ ")"]
      else ["let x4_pow_" ++ toString s ++ " := mulmod(x4_pow_" ++ toString (s - 1)
              ++ ", x4, r)"]
  let vLines := ["let v := calldataload(Q_EVAL_CPTR)"]
    ++ (((List.range nSets).drop 1).map fun s =>
        "v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, " ++ hashHex (s * wordBytes)
          ++ ")), x4_pow_" ++ toString s ++ ", r), r)")
    ++ ["v := addmod(v, mulmod(mload(F_EVAL_MPTR), x4_pow_" ++ toString nSets
          ++ ", r), r)"]
  let (pairIdxEnd,msmLines) := pairs
  let fComBase := finalMsmScratch + pairIdxEnd * g1MsmPairBytes
  (head ++ x4Lines ++ vLines ++ msmLines
    ++ ["mcopy(" ++ hashHex fComBase ++ ", F_COM_MPTR, " ++ hashHex g1Bytes ++ ")",
        "mstore(" ++ hashHex (fComBase + g1Bytes) ++ ", x4_pow_" ++ toString nSets ++ ")"]
    ++ ["if success {",
        "    // exact EIP-2537 G1MSM cost for " ++ toString finalMsmTerms ++ " pair(s)",
        "    success := staticcall(" ++ toString (Midfall.Yul.g1MsmGasPairs finalMsmTerms)
          ++ ", 0x0c, " ++ hashHex finalMsmScratch ++ ", " ++ hashHex finalMsmLen
          ++ ", FINAL_COM_MPTR, " ++ hashHex g1Bytes ++ ")",
        "    success := and(success, eq(returndatasize(), " ++ hashHex g1Bytes ++ "))",
        "}",
        "mstore(V_MPTR, v)"])

def final (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Grouping) (trunc : Bool) :=
  result m d w bs trunc bs.length (materialize m d w bs)

def blocks (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (s : IntermediateSets) (bs : Grouping) (trunc : Bool) :=
  [walk (rotations s)] ++
    (if powerCount bs > 0 then [powers (powerCount bs) trunc] else []) ++
    (enumIdx bs).map (evaluationAt s w.pcsQEvalSourceTableMptr) ++
    [interpolate s,final m d w bs trunc,pair w]

end Render

end Pcs




end Midfall.CheckedGenerator.Coverage
