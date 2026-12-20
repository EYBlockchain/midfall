import Midfall.Compiler.Coverage.Pcs.Cursor

/-! The trace, scratch-length and fused-MSM checks all succeed at the exact cursor positions. -/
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

def traceGroup? (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout) :
    Nat × List CommitmentEntry → Except Fault Cursor := fun (setIdx,cs) => do
  let nonIdentityTerms := qComTermsForSet m d cs
  let traceScratch := w.pcsQComTraceScratchMptr
  if nonIdentityTerms == 0 then
    pure (0, ["mcopy(" ++ hashHex traceScratch ++ ", G1_IDENTITY_MPTR, "
      ++ hashHex g1Bytes ++ ")",
      "trace_point(" ++ toString (40000 + setIdx) ++ ", " ++ hashHex traceScratch ++ ")"])
  else do
    let (pairIdxEnd, ls) ← group? m d (tracePass w) (0,[]) (setIdx,cs)
    unless pairIdxEnd == nonIdentityTerms do
      throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1396")
    let msmLen := nonIdentityTerms * g1MsmPairBytes
    pure (pairIdxEnd, ls ++ ["// exact EIP-2537 G1MSM cost for " ++ toString nonIdentityTerms
        ++ " pair(s)",
      "let q_com_trace_ok_" ++ toString setIdx ++ " := staticcall("
        ++ toString (Midfall.Yul.g1MsmGasPairs nonIdentityTerms) ++ ", 0x0c, "
        ++ hashHex traceScratch ++ ", " ++ hashHex msmLen ++ ", " ++ hashHex traceScratch
        ++ ", " ++ hashHex g1Bytes ++ ")",
      "q_com_trace_ok_" ++ toString setIdx ++ " := and(q_com_trace_ok_" ++ toString setIdx
        ++ ", eq(returndatasize(), " ++ hashHex g1Bytes ++ "))",
      "if iszero(q_com_trace_ok_" ++ toString setIdx ++ ") { mstore(TRACE_U256_MPTR, "
        ++ toString (40000 + setIdx) ++ ") revert(TRACE_U256_MPTR, " ++ hashHex wordBytes
        ++ ") }",
      "trace_point(" ++ toString (40000 + setIdx) ++ ", " ++ hashHex traceScratch ++ ")"])

def traceBlock? (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Grouping) : Except Fault Lines := do
  let perSet ← (enumIdx bs).mapM (traceGroup? m d w)
  pure ("// materialize per-set q_com inputs for trace logging" :: perSet.flatMap Prod.snd)

def final? (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Grouping) (trunc : Bool) (n : Nat) : Except Fault Lines := do
  let shape := finalMsmShape m d bs
  unless shape.terms * g1MsmPairBytes == shape.inputBytes do
    throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1677")
  let (pairIdxEnd, msmLines) ← materialize? m d w bs
  unless pairIdxEnd + 1 == shape.terms do
    throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1816")
  pure (result m d w bs trunc n (pairIdxEnd,msmLines))

theorem traceGroup_ok (h : Columns m d) (w : VerifierMemoryLayout)
    (z : Nat × List CommitmentEntry) : ∃ x, traceGroup? m d w z = .ok x := by
  obtain ⟨i,cs⟩ := z
  simp only [traceGroup?]
  split
  · exact ⟨_,rfl⟩
  rw [group_ok h]
  have hc := group_cursor m d (tracePass w) i cs
  generalize group m d (tracePass w) (0,[]) (i,cs) = t at hc ⊢
  obtain ⟨n,ls⟩ := t
  dsimp only at hc
  subst n
  simp only [bind,Except.bind,pure,Except.pure,beq_self_eq_true]
  exact ⟨_,rfl⟩

theorem traceBlock_ok (h : Columns m d) (w : VerifierMemoryLayout) (bs : Grouping) :
    ∃ ls, traceBlock? m d w bs = .ok ls := by
  obtain ⟨xs,he,_⟩ := traverse (xs := enumIdx bs) (fun z _ => traceGroup_ok h w z)
  unfold traceBlock?
  rw [he]
  exact ⟨_,rfl⟩

theorem final_ok (h : Columns m d) (he : i = bs.length) :
    final? m d w bs tr i = .ok (final m d w bs tr) := by
  have width : (finalMsmShape m d bs).terms * g1MsmPairBytes =
      (finalMsmShape m d bs).inputBytes := rfl
  simp only [final?,width,beq_self_eq_true,materialize_ok h,he,final]
  have hc := materialize_cursor m d w bs
  generalize materialize m d w bs = t at hc ⊢
  obtain ⟨n,ls⟩ := t
  dsimp only at hc
  simp only [bind,Except.bind,pure,Except.pure,hc,beq_self_eq_true]
  rfl

end Render

end Pcs


#assert_axioms Pcs.Render.traceGroup_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.traceBlock_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.final_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
