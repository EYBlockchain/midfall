import Midfall.Compiler.Coverage.Flow.PcsCodeTrace
import Midfall.Compiler.Coverage.Flow.PcsPrintInterpolation

/-! Exact raw AST for successful PCS generation, independent of scratch allocation. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsCode

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {m : ConstraintSystemMeta} {d : Data} {w : VerifierMemoryLayout}
  {phase : Pass} {tr : Bool} {q cur : String} {acc : Cursor}
  {es : List CommitmentEntry} {c : CommitmentEntry}

def head : Body :=
  [ylet "x4" (yop Op.mload [yvar "X4_MPTR"]),
   ylet "lin_x_split" (yop Op.mload [yvar "QUOTIENT_MPTR"]),
   ylet "lin_one_minus_x_n" (yop Op.mload [yop Op.add [yvar "QUOTIENT_MPTR",ylit wordBytes]]),
   ylet "Q_EVAL_CPTR" (yop Op.mload [yvar "Q_EVAL_CPTR_MPTR"])]

def checkSize := yset "success" (yop Op.and [yvar "success",
  yop Op.eq [yop Op.returndatasize [], ylit g1Bytes]])

def call (gas : E) (code inp bytes : Nat) (out : E) :=
  yset "success" (yop Op.staticcall [gas,ylit code,ylit inp,ylit bytes,out,ylit g1Bytes])

def invoke (gas : E) (code inp bytes : Nat) (out : E) :=
  yif (yvar "success") [call gas code inp bytes out,checkSize]

def storeV := yexpr (yop Op.mstore [yvar "V_MPTR",yvar "v"])

def result (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Pcs.Render.Grouping) (tr : Bool) (n : Nat) (pairs : Cursor) : Body :=
  let shape := finalMsmShape m d bs
  let a := w.pcsFinalMsmScratchMptr
  head ++ pcsX4PowersAst n tr ++ pcsVLinesAst n ++ pairs.2 ++
  pcsMsmPair (addr a pairs.1) (yvar "F_COM_MPTR") (yvar ("x4_pow_" ++ toString n)) ++
  [invoke (ylit (Midfall.Yul.g1MsmGasPairs shape.terms)) 0x0c a shape.inputBytes
     (yvar "FINAL_COM_MPTR"),storeV]

def final (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Pcs.Render.Grouping) (tr : Bool) :=
  result m d w bs tr bs.length (materialize m d w bs)

def final? (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Pcs.Render.Grouping) (tr : Bool) (n : Nat) : Except Fault Body := do
  let shape := finalMsmShape m d bs
  unless shape.terms * g1MsmPairBytes == shape.inputBytes do
    throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1677")
  let (k,ls) ← materialize? m d w bs
  unless k + 1 == shape.terms do
    throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1816")
  pure (result m d w bs tr n (k,ls))

theorem final_eq (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (bs : Pcs.Render.Grouping) (tr : Bool) (n : Nat) :
    pcsBlock5Ast m d bs n w.pcsFinalMsmScratchMptr tr = final? m d w bs tr n := by
  have hf (st : Cursor) :
      result m d w bs tr n st = head ++ pcsX4PowersAst n tr ++ pcsVLinesAst n ++ st.2 ++
      (pcsMsmPair (addr w.pcsFinalMsmScratchMptr st.1) (yvar "F_COM_MPTR")
        (yvar ("x4_pow_" ++ toString n)) ++
        [invoke (ylit (Midfall.Yul.g1MsmGasPairs (finalMsmShape m d bs).terms)) 0x0c
          w.pcsFinalMsmScratchMptr (finalMsmShape m d bs).inputBytes
          (yvar "FINAL_COM_MPTR"),storeV]) := by
    rw [result]
    exact List.append_assoc ..
  simp only [pcsBlock5Ast,final?,hf]
  rfl

theorem final_ok (h : Pcs.Render.Columns m d) (he : n = bs.length) :
    pcsBlock5Ast m d bs n w.pcsFinalMsmScratchMptr tr = .ok (final m d w bs tr) := by
  have width : (finalMsmShape m d bs).terms * g1MsmPairBytes =
      (finalMsmShape m d bs).inputBytes := rfl
  simp only [final_eq,final?,width,beq_self_eq_true,materialize_ok h,he,final]
  have hc := total m d w bs
  generalize materialize m d w bs = t at hc ⊢
  obtain ⟨a,b⟩ := t
  dsimp only at hc
  simp only [bind,Except.bind,pure,Except.pure,hc,beq_self_eq_true]
  rfl

def walk (z : Generator.IntermediateSets) :=
  let rs := Pcs.Render.rotations z
  pcsBlock1Ast rs (intMaxOr 0 rs) (intMinOr 0 rs) false z.pointSets

def interpolation (z : Generator.IntermediateSets) :=
  pcsBlock4Ast z.pointSets.length (Pcs.Render.rotations z) z.pointSets

def blocks (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout)
    (z : Generator.IntermediateSets) (bs : Pcs.Render.Grouping) (tr : Bool) : List Body :=
  [walk z,pcsBlock2Ast (Pcs.Render.powerCount bs) tr] ++
  PcsText.slots z w.pcsQEvalSourceTableMptr bs ++
  [interpolation z,final m d w bs tr,pcsBlock6Ast w.pcsPairingScratchMptr]

theorem generated (h : Pcs.Planned m d z bs) (hf : Pcs.Render.Columns m d)
    (w : VerifierMemoryLayout) (tr : Bool) :
    computationsAst m d w tr false = .ok (blocks m d w z bs tr) := by
  rw [computationsAst]
  refine consume h.generated ?_
  dsimp only
  rw [ite_eq_right (mt beq_iff_eq.mp (Nat.ne_of_gt h.positive))]
  refine consume h.grouped ?_
  refine consume (Pcs.Render.mapped (f := fun (i,es) =>
    pcsBlock3Ast i es z w.pcsQEvalSourceTableMptr) ?_) ?_
  · rintro ⟨_,_⟩ _
    rfl
  obtain ⟨_,ht⟩ := trace_ok hf w bs
  refine consume ht (consume (final_ok hf h.groups.size.symm) ?_)
  have hp := Pcs.Render.power_positive h
  unfold Pcs.Render.powerCount at hp
  simp only [ite_eq_left hp,Bool.false_eq_true,ite_false,List.append_nil]
  rfl

#assert_axioms generated [propext, Classical.choice, Quot.sound] native []

end PcsCode

end Midfall.CheckedGenerator.Coverage.Flow
