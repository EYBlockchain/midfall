import Midfall.Reference.AccumulatorVerdict
import Midfall.Reference.Calldata.Codec
import Midfall.Reference.Calldata.Layout
import Midfall.Reference.Common.Bytes
import Midfall.Reference.Common.Codec
import Midfall.Reference.Common.Curve
import Midfall.Reference.Common.Json
import Midfall.Reference.Common.Keccak
import Midfall.Reference.Common.Word
import Midfall.Reference.Exec.Accumulator
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Circuit
import Midfall.Reference.Exec.Domain
import Midfall.Reference.Exec.Error
import Midfall.Reference.Exec.Features
import Midfall.Reference.Exec.Kzg.GSMul
import Midfall.Reference.Exec.Kzg.Msm
import Midfall.Reference.Exec.Kzg.MultiOpen
import Midfall.Reference.Exec.Kzg.Params
import Midfall.Reference.Exec.Kzg.Utils
import Midfall.Reference.Exec.Linearization
import Midfall.Reference.Exec.Logup
import Midfall.Reference.Exec.Native
import Midfall.Reference.Exec.NativeIffMsgs
import Midfall.Reference.Exec.Pcs
import Midfall.Reference.Exec.Permutation
import Midfall.Reference.Exec.Query
import Midfall.Reference.Exec.Transcript
import Midfall.Reference.Exec.TranscriptLog
import Midfall.Reference.Exec.TranscriptLogSized
import Midfall.Reference.Exec.Trash
import Midfall.Reference.Exec.Types
import Midfall.Reference.Exec.Verifier
import Midfall.Reference.Exec.VerifyingKey
import Midfall.Reference.Theory.Lemmas
import Midfall.Reference.Verdict
import Midfall.Reference.Accepts
import Midfall.Spec.Assumptions.BasePrime
import Midfall.Spec.Assumptions.Codec
import Midfall.Spec.Assumptions.Eip2537
import Midfall.Spec.Assumptions.Pairing
import Midfall.Spec.Assumptions.TwoAdicity
import Midfall.Spec.Externals
import Midfall.Spec.Exclusions
import Midfall.Spec.Input
import Midfall.Spec.Shell
import Midfall.Spec.Verdict
import Midfall.Spec.Precompiles
import Midfall.Spec.Supported

import Midfall.Ir.Layout
import Midfall.Ir.Names
import Midfall.Ir.Expr
import Midfall.Ir.Code
import Midfall.Ir.Sem
import Midfall.Ir.Check
import Midfall.Ir.World
import Midfall.Ir.Lint
import Midfall.Ir.Deco
import Midfall.Ir.Cst
import Midfall.Ir.PCode
import Midfall.Ir.Helpers
import Midfall.Ir.Blocks.Transcript
import Midfall.Ir.Blocks.Opening
import Midfall.Ir.Blocks.Final
import Midfall.Ir.Blocks.VkLoad
import Midfall.Ir.Qvm.Instr
import Midfall.Ir.Blocks.Quotient.Layout
import Midfall.Ir.Blocks.Quotient.Arms
import Midfall.Ir.Blocks.Quotient.Modarith7
import Midfall.Ir.Blocks.Quotient.Dispatch
import Midfall.Ir.Blocks.Quotient.Block
import Midfall.Gen.Print
import Midfall.Gen.ToCst
import Midfall.Proofs.Yul.Bytes
import Midfall.Proofs.Yul.CallRun
import Midfall.Proofs.Yul.Expr
import Midfall.Proofs.Yul.Memory
import Midfall.Proofs.Yul.Run
import Midfall.Proofs.Yul.Word
import Midfall.Proofs.Yul.World
import Midfall.Proofs.Lowering.Block
import Midfall.Proofs.Lowering.Call
import Midfall.Proofs.Lowering.Inv
import Midfall.Proofs.Lowering.Loop
import Midfall.Proofs.Lowering.MayFail
import Midfall.Proofs.Lowering.Precompile
import Midfall.Proofs.Lowering.Sound
import Midfall.Proofs.Lowering.Stmt
import Midfall.Proofs.Lowering.Window
import Midfall.Proofs.Quotient
import Midfall.Proofs.Coverage.Attr
import Midfall.Proofs.Coverage.Blocks.Opening
import Midfall.Proofs.Coverage.Blocks.Quotient.Setup
import Midfall.Proofs.Coverage.Blocks.Quotient.NativeCheck
import Midfall.Proofs.Coverage.Blocks.Quotient.Arith
import Midfall.Proofs.Coverage.Blocks.Quotient.Arms
import Midfall.Proofs.Coverage.Blocks.Quotient.CLoop
import Midfall.Proofs.Coverage.Blocks.Quotient.Ma7Bytes
import Midfall.Proofs.Coverage.Blocks.Quotient.Record
import Midfall.Proofs.Coverage.Blocks.Quotient.Ma7Groups
import Midfall.Proofs.Coverage.Blocks.Quotient.Ma7
import Midfall.Proofs.Coverage.Blocks.Quotient.Fold
import Midfall.Proofs.Coverage.Blocks.Quotient.Native
import Midfall.Proofs.Coverage.Blocks.Quotient.Loop
import Midfall.Proofs.Coverage.Blocks.Quotient.Block
import Midfall.Proofs.Coverage.Blocks.Quotient.Sites
import Midfall.Proofs.Coverage.Blocks.Transcript
import Midfall.Proofs.Coverage.Cursor
import Midfall.Proofs.Coverage.Ext
import Midfall.Proofs.Coverage.Flags
import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Mono
import Midfall.Proofs.Coverage.Seq
import Midfall.Proofs.Coverage.Triples
import Midfall.Proofs.Algebra.Meaning.Opening
import Midfall.Proofs.Algebra.Meaning.Quotient.Ma7Sem
import Midfall.Proofs.Algebra.Meaning.Quotient.Run
import Midfall.Proofs.Algebra.Meaning.Transcript
import Midfall.Proofs.Algebra.Rules
import Midfall.Proofs.Algebra.Word.Modexp
import Midfall.Proofs.Algebra.Word.ModR
import Midfall.Proofs.Text.Link
import Midfall.Examples.ExcA
import Midfall.Examples.ExcB
import Midfall.Examples.ExcC
import Midfall.Examples.FlagLoop
import Midfall.Examples.Guard
import Midfall.Examples.ParamInst
import Midfall.Examples.ParamMean
import Midfall.Examples.Probe
import Midfall.Examples.Qvm
import Midfall.Examples.Rom
import Midfall.Examples.Round3
import Midfall.Examples.Slice
import Midfall.Proofs.Checks
import Midfall.Statements

/-!
# Midfall: formal verification of the generated Solidity verifier

## Purpose
Root of the `Midfall` library. It imports every module, so that building it checks all of them:
* `Midfall/Reference/`: the Lean port of the Rust halo2 verifier (see its `README.md`);
* `Midfall/Spec/` and `Midfall/Statements.lean`: what the statements mention, and the statements;
* `Midfall/Ir/`: the layout, the annotated code type with its meaning and its check, the
  decorated code and syntax tree, the helpers and the first block builders;
* `Midfall/Gen/`: the printer (the generator itself is not written yet);
* `Midfall/Proofs/`: soundness of the check, the acceptance triples, the link from printed text
  to code; `Midfall/Proofs/Checks.lean` prints the axioms of the named theorems;
* `Midfall/Examples/`: regression examples.

## Main definitions
None; this file only imports.

## Main statements
None. The headline statements are stated, not yet proved, in `Midfall/Statements.lean`, the
project's reading guide.

## Proof strategy
Not applicable.

## Assumptions
None. The named assumptions are in `Midfall/Spec/Assumptions/` (docs/SPEC.md §2.6).

## References
docs/SPEC.md §3 (layers); docs/PLAN.md §5 (structure of the code and the proofs, file tree in
§5.2); docs/reference-port-inventory.md (what was copied from the earlier project, and from
where).
-/
