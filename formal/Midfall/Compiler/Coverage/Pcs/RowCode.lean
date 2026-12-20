import Midfall.Compiler.Coverage.Pcs.RotationMem

/-! Every reverse interpolation row resolves the right point references and uses the exact generator text. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

variable {s : IntermediateSets} {m : ConstraintSystemMeta} {d : Data}
  {w : VerifierMemoryLayout} {bs : Grouping} {cs : List CommitmentEntry}
  {i j : Nat} {r : Int} {ps : List Int} {p : Pass} {a : Cursor} {tr : Bool}

def rot? (sets : IntermediateSets) (rot : Int) : Except Fault String :=
  match (rotations sets).findIdx? fun r => r == rot with
  | some idx => pure ("rot_pt_" ++ toString idx)
  | none => throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1469")

theorem rot_ok (h : r ∈ rotations s) : rot? s r = .ok (rotPt s r) := by
  rw [rot?,indexOf h]
  rfl

def row? (sets : IntermediateSets) (setIdx : Nat) : Except Fault Lines := do
  let rotPtRef := rot? sets
  let points ← listGetMut sets.pointSets setIdx "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1474"
  let m := points.length
  let proofEval := "calldataload(add(Q_EVAL_CPTR, " ++ hashHex (setIdx * wordBytes) ++ "))"
  let setEvalOffsetWords := (sets.pointSets.take setIdx).map List.length
    |>.foldl (fun a b => a + b) 0
  let head := ["// --- set " ++ toString setIdx ++ " (cardinality " ++ toString m ++ ") ---", "{"]
  if m == 1 then do
    let p0 ← listGetMut points 0 "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1497"
    let pt ← rotPtRef p0
    let ev := "mload(add(Q_EVAL_SET_MPTR, " ++ hashHex (setEvalOffsetWords * wordBytes) ++ "))"
    pure (head ++ ["let dx0 := addmod(x3, sub(r, " ++ pt ++ "), r)",
      "let dx0_inv := scalar_inv(dx0)",
      "let eval := mulmod(addmod(" ++ proofEval ++ ", sub(r, " ++ ev ++ "), r), dx0_inv, r)",
      "f_eval := addmod(mulmod(f_eval, x2, r), eval, r)", "}"])
  else do
    let dxLines ← (enumIdx points).mapM fun (j, point) => do
      let pt ← rotPtRef point
      pure ("let dx_" ++ toString j ++ " := addmod(x3, sub(r, " ++ pt ++ "), r)")
    let lbasisLines ← (enumIdx points).mapM fun (j, pointJ) => do
      let pj ← rotPtRef pointJ
      let inner := (enumIdx points).filterMap fun (k, pointK) =>
        if k == j then none else some pointK
      let terms ← inner.mapM fun pointK => do
        let pk ← rotPtRef pointK
        pure ("lbasis_" ++ toString j ++ " := mulmod(lbasis_" ++ toString j
          ++ ", addmod(" ++ pj ++ ", sub(r, " ++ pk ++ "), r), r)")
      pure (["let lbasis_" ++ toString j ++ " := 1"] ++ terms)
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
    let termLines ← (List.range m).mapM fun j => do
      let evJ := "mload(add(Q_EVAL_SET_MPTR, " ++ hashHex ((setEvalOffsetWords + j) * wordBytes) ++ "))"
      pure (["let term_" ++ toString j ++ " := mulmod(mulmod(" ++ evJ ++ ", dx_inv_" ++ toString j
        ++ ", r), lbasis_inv_" ++ toString j ++ ", r)",
        "eval := addmod(eval, sub(r, term_" ++ toString j ++ "), r)"])
    pure (head ++ dxLines ++ lbasisLines.flatten ++ bpLines
      ++ ["let bq := scalar_inv(bp_" ++ toString (n - 1) ++ ")"] ++ bqLines
      ++ ["let " ++ invName 0 ++ " := bq"] ++ denInvLines
      ++ ["let eval := mulmod(" ++ proofEval ++ ", den_inv, r)"]
      ++ termLines.flatten
      ++ ["f_eval := addmod(mulmod(f_eval, x2, r), eval, r)", "}"])

theorem inner_mem {x : Int} (h : x ∈ others ps i) : x ∈ ps := by
  obtain ⟨⟨k,u⟩,hm,he⟩ := List.mem_filterMap.mp h
  dsimp only at he
  split at he
  · contradiction
  · cases he; exact (List.of_mem_zip hm).2

set_option maxHeartbeats 450000 in
theorem row_ok (h : s.pointSets[i]? = some ps) :
    row? s i = .ok (row s i ps) := by
  have hp := List.mem_of_getElem? h
  have hr : ∀ u ∈ ps, u ∈ rotations s := fun _ hu => rotations_mem.mpr ⟨ps,hp,hu⟩
  rw [row?]
  refine consume (read h _) ?_
  dsimp only
  by_cases hn : ps.length == 1
  · cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [if_pos hn,row,if_pos hn]
      refine consume (read (x := p) rfl _) ?_
      exact consume (rot_ok (hr p List.mem_cons_self)) rfl
  · rw [if_neg hn,row,if_neg hn]
    refine consume (mapped (f := difference s) ?_) ?_
    · rintro ⟨j,r⟩ hj
      exact consume (rot_ok (hr r (List.of_mem_zip hj).2)) rfl
    refine consume (mapped (f := basis s ps) ?_) ?_
    · rintro ⟨j,r⟩ hj
      refine consume (rot_ok (hr r (List.of_mem_zip hj).2)) ?_
      refine consume (mapped (f := fun k => factor j (rotPt s r) (rotPt s k)) ?_) rfl
      intro k hk
      exact consume (rot_ok (hr _ (inner_mem (i := j) hk))) rfl
    refine consume (mapped (f := term (prefixWords s i)) ?_) rfl
    intros; rfl

def interpolate? (sets : IntermediateSets) : Except Fault Lines := do
  let distinctRotations := rotations sets
  let nSets := sets.pointSets.length
  let rotPtRefs ← (enumIdx distinctRotations).mapM fun (i, _rot) =>
      pure ("let rot_pt_" ++ toString i ++ " := mload(add(ROT_POINTS_MPTR, "
        ++ hashHex (i * wordBytes) ++ "))")
  let setBlocks ← (List.range nSets).reverse.mapM (row? sets)
  pure (["// f_eval via Horner over " ++ toString nSets ++ " reversed set(s)",
    "let x2 := mload(X2_MPTR)", "let x3 := mload(X3_MPTR)", "let f_eval := 0",
    "let Q_EVAL_CPTR := mload(Q_EVAL_CPTR_MPTR)"] ++ rotPtRefs ++ setBlocks.flatten
    ++ ["mstore(F_EVAL_MPTR, f_eval)"])

theorem interpolate_ok (s : IntermediateSets) :
    interpolate? s = .ok (interpolate s) := by
  rw [interpolate?]
  refine consume (mapped (f := rotLocal) ?_) ?_
  · rintro ⟨i,r⟩ _; rfl
  refine consume (mapped (f := fun i => row s i (s.pointSets.getD i [])) ?_) rfl
  intro i hi
  have hk := List.mem_range.mp (List.mem_reverse.mp hi)
  simpa only [List.getD,List.getElem?_eq_getElem hk,Option.getD_some] using
    row_ok (List.getElem?_eq_getElem hk)

end Render

end Pcs


#assert_axioms Pcs.Render.rot_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.inner_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.row_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.interpolate_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
