import Midfall.Compiler.Coverage.Flow.PcsCodeCursor

/-! Prove successful generation of the mandatory trace traversals even when trace rows are discarded. -/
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

def traceOne (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout) :
    Nat × List CommitmentEntry → Except Fault Body
  | (j,cs) => do
    let scratch := w.pcsQComTraceScratchMptr
    let n := qComTermsForSet m d cs
    if n == 0 then
      pure [yexpr (yop Op.mcopy [ylit scratch, yvar "G1_IDENTITY_MPTR", ylit g1Bytes]),
            yexpr (ycall "trace_point" [ylit (40000+j), ylit scratch])]
    else do
      let (endIdx,ls) ← group? m d (tracePass w) (0,[]) (j,cs)
      unless endIdx == n do
        throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1396")
      let ok := "q_com_trace_ok_" ++ toString j
      pure (ls ++ [ylet ok (yop Op.staticcall [ylit (Midfall.Yul.g1MsmGasPairs n),
            ylit 0x0c, ylit scratch, ylit (n * g1MsmPairBytes), ylit scratch, ylit g1Bytes]),
          yset ok (yop Op.and [yvar ok,yop Op.eq [yop Op.returndatasize [],ylit g1Bytes]]),
          yif (yop Op.iszero [yvar ok])
            [yexpr (yop Op.mstore [yvar "TRACE_U256_MPTR", ylit (40000 + j)]),
             yexpr (yop Op.revert [yvar "TRACE_U256_MPTR", ylit wordBytes])],
          yexpr (ycall "trace_point" [ylit (40000 + j), ylit scratch])])

theorem traceOne_ok (h : Pcs.Render.Columns m d) (w : VerifierMemoryLayout)
    (t : Nat × List CommitmentEntry) : ∃ b, traceOne m d w t = .ok b := by
  rcases t with ⟨j,cs⟩
  simp only [traceOne]
  split
  · exact ⟨_,rfl⟩
  rw [group_ok h]
  have hc := trace_count m d (tracePass w) j cs
  generalize group m d (tracePass w) (0,[]) (j,cs) = t at hc ⊢
  obtain ⟨n,ls⟩ := t
  dsimp only at hc
  subst n
  simp only [bind,Except.bind,pure,Except.pure,beq_self_eq_true]
  exact ⟨_,rfl⟩

theorem trace_ok (h : Pcs.Render.Columns m d) (w : VerifierMemoryLayout) (bs : Pcs.Render.Grouping) :
    ∃ b, pcsTraceBlockAst m d bs w.pcsQComTraceScratchMptr = .ok b := by
  obtain ⟨xs,he,_⟩ := Pcs.traverse (xs := enumIdx bs) (fun z _ => traceOne_ok h w z)
  refine ⟨xs.flatten,?_⟩
  rw [pcsTraceBlockAst]
  exact consume he rfl

#assert_axioms trace_ok [propext, Classical.choice, Quot.sound] native []

end PcsCode

end Midfall.CheckedGenerator.Coverage.Flow
