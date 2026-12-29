# J. The code: T10 (no panic)

Status (2026-12-27, wave 2). **T10 as restated by C7 is false**, kernel-checked:
`Code/Refute.lean`, `not_noPanic : ¬ Statements.NoPanic` at `p = 7681` on the toy group, with
`KeyOf` and `EnvOk` proved (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`). `KeyOf`
lacks three checks that the planner makes (§3, findings F1-F3). The proof of the corrected
statement (`noPanic_of_gaps`, which adds those three checks as `KeyGaps`) is **[proved]** with no
`sorry` (§5). Stages 1 and 2 (`parseTrace`, `readAlgebra`, the whole first half) and stages 3 and
4 (`linearize_safe`, `multiPrepare_safe`) are **[proved]**.
Source: [research/15-panic-sites.md](research/15-panic-sites.md) (R/15), whose site table is not
repeated here.

Build: `cd formal/security && lake build MidfallSecurity.Code.Refute MidfallSecurity.Code.NoPanic`
(Refute: about 30 s and 3.5 GB; the rest reuses the main package's oleans).

Files, all under `formal/security/MidfallSecurity/Code/`:

| File | Content |
|---|---|
| `Safe.lean` | The judgement `Safe S m Q` ("from every state, `m` panics only at a site in `S`, and its value satisfies `Q`"), dual to the main package's `Reads`; rules for bind, lift, guards, `foldlM`, `mapM`, `for` loops, `mapExceptArray`; the transcript primitives never panic |
| `Trace.lean` | Stage 1: `parseTrace_safe` |
| `FirstHalf.lean` | Stage 2 and the first half: `readFixedEvals_safe`, `permEvaluate_safe`, `logupEvaluate_safe`, `readAlgebra_safe`, `firstHalf_safe`; the size records `TraceRows`, `AlgRows`, `PermEvalOk` |
| `NoPanic.lean` | `KeyGaps`, `QueryWf`, stages 3 and 4 (`Identities.lean`, `MultiPrepare.lean`), `prepareFromAlgebra_safe`, `noPanic_of_gaps` |
| `Refute.lean` | The counterexample to T10 (F1): `verify_panics`, `keyOfA`, `not_noPanic` |

## 1. What the verifier computes

`verify` (`Reference/Native.lean`) runs `prepare` from `Transcript.initWithHash H π`, then
`assertEmpty`, then the Boolean pairing check. `verify_split` (`Spec/Exclusions.lean`) cuts it after
the reads: `runUpToAlgebra` (`parseTrace`, the shape check, `readAlgebra`), then
`prepareFromAlgebra` (`linearize`, then `multi_prepare` with the `Error::Opening` collapse, which
re-throws panics unchanged). `assertEmpty` and the pairing check fail only with ordinary errors.

## 2. The statement

`Statements.NoPanic` (T10, C7): for every admissible environment (`EnvOk`), every key of a circuit
(`KeyOf`), every instance of fewer than `2^31` values and every proof, a panic of `verify` is at
`plonk/logup.rs:460` or `poly/kzg/mod.rs:479`. C7 and R/15 §5 assumed that `KeyOf` carries the
planner's query bounds and `permQueried`; it carries neither (`Core/Key.lean`: `KeyShape` is
`TraceKey`, `PointSetsFixed` and the blinding bound; `QueriesConsistent` constrains only the
queries an expression names).

## 3. Findings: three sites `KeyOf` does not exclude

Each recipe starts from layer I's gate-only toy key (`Witness/CoreToy.lean`: `Fr 7681`, `n = 16`,
one fixed column `q`, one advice column `a`, two instance columns, the gate `q · (a² − inst)`,
inputs `inst = #[4, 9, 25]`, the honest messages `msgsLit`: 8 messages, 368 bytes with the
extra scalar below).

**F1. An advice query of a column that does not exist: `plonk/verifier.rs:605`.**
*Key:* `cs.adviceQueries` with one more entry `(advice column 1, Rotation.cur)`;
`numAdviceColumns = 1`; no expression reads the new query. *Bytes:* `msgsWire env msgsA`, the
honest messages with one more scalar (any value; `0` here) after the first advice evaluation
(message 4), 368 bytes. *Result:* `Fault.panic "proofs/src/plonk/verifier.rs:605"`
(`collectQueries` indexes the row of advice commitments, which has `numAdviceColumns` entries, at
column 1). *Status:* **kernel-checked**: `verify_panics`, `keyOfA`, `not_noPanic`. Every field of
`KeyOf` still holds: the advice-query list enters it only through `QueriesConsistent` (queries an
expression names), `TraceKey.evals` (distinct names) and `PointSetsFixed` (the grouping). The pinned
Rust verifier indexes `advice_commitments[column.index()]` at the same line and panics too.
*Found by:* writing the cut of stage 3 (§4): reading `collectQueries` (`Exec/Verifier.lean:774`)
against the fields of `KeyOf`, the bound on `q.2.1.index` at `:605` had no field to come from; the
planner's `keyChecks` ("advice queries", `Gen/Plan/Protocol.lean:265`) has it. Confirmed by a
compiled run (scratch `N1.lean`), then by the kernel.

**F2. A permutation column with no query in the current row: `plonk/circuit.rs:2074`, `:2084`,
`:2094`.** *Key:* `cs.permutation := ⟨#[instance column 0]⟩`, `vk.permutation := ⟨#[com tau [0, 1]]⟩`
(the sigma commitment of the identity permutation); the toy has no query of instance column 0 at
`Rotation.cur` in the instance-query list that `getAnyQueryIndex` searches (the column type is part
of `Column`'s equality). *Bytes:* the first message twice, the next two, then ten scalars `0`.
*Result:* `panic proofs/src/plonk/circuit.rs:2094`. `CountsAgree` and `PointSetsFixed` evaluate
to `true`. *Status:* compiled run (scratch `N3.lean`); `KeyOf` checked by reading only (the sigma
field: `com tau [0, 1]` is the commitment of the identity sigma polynomial), not kernel-checked.
*Found by:* the same reading, of `Permutation.expressions` (`Exec/Permutation.lean:324`), whose
`getAnyQueryIndex` has no `KeyOf` field behind it; R/15 §3 lists the planner's `permQueried` as
the missing condition, and C7 took it to be part of `KeyOf`.

**F3. A fixed query of a column with no commitment: `plonk/verifier.rs:640`.** *Key:* the gate's
`q` read as `.fixed {index := some 0, columnIndex := 1, rotation := .cur}`, and
`cs.fixedQueries := #[(fixed column 1, Rotation.cur)]`; `numFixedColumns = 1`, one fixed
commitment. *Bytes:* the honest messages. *Result:* `panic proofs/src/plonk/verifier.rs:640`.
`CountsAgree` holds (it compares counts only). *Status:* compiled run (scratch `N2.lean`); `KeyOf`
not checked beyond `TraceKey` and `PointSetsFixed`. *Found by:* the same reading of
`collectQueries` (`:640`); the planner's "fixed queries" check is the missing bound.

Not a finding: `linearization/verifier.rs:84` (a gate selector with no fixed commitment) is
excluded by `KeyOf`: `TraceKey.selectors` makes every simple-selector column a fixed column, and
`KeyOf.fixed` gives every fixed column a commitment.

**Proposal C7' (for the main session).** Add to `KeyOf` (or `KeyShape`) the three fields of
`KeyGaps` (`Code/NoPanic.lean`): every advice query is of an advice column, every fixed query is of
a fixed column, and `Midfall.Gen.permQueried vk.cs`. All three are checks the planner already
makes, so every key the generator accepts has them. With them, `noPanic_of_gaps` is T10.

## 4. The cut

| Stage | Lemma | Sites it can reach | Excluded by | Status |
|---|---|---|---|---|
| 1 | `parseTrace_safe` | `logup.rs:237`, `:329`, `permutation/verifier.rs:45` | `TraceKey.chunks`, `.degree` | **[proved]** |
| 2 | `readAlgebra_safe` | `verifier.rs:348`, `:366`, `:370`, `:410`, `arithmetic.rs:83` | `TraceKey.rotations`, `.instances`, `.counts.1`, `inst.size < 2^31` (`window_eq`) | **[proved]** |
| 1+2 | `firstHalf_safe` | none | the above, `EnvOk.committed` | **[proved]** |
| 3 | `linearize_safe` | R/15 §1.2; only `logup.rs:460` allowed | `KeyOf` (`shape`, `queries`, `fixed`), `KeyGaps`, the sizes `TraceRows`, `AlgRows`, `TraceShape`, `AlgebraShape` | **[proved]** |
| 4 | `multiPrepare_safe` | R/15 §1.3; only `kzg/mod.rs:479` allowed | `EnvOk.dummy`, `QueryWf` of the queries | **[proved]** |
| 3+4 | `prepareFromAlgebra_safe` | the two allowed | the above | **[proved]** from 3, 4 |
| all | `noPanic_of_gaps` | the two allowed | the above, `verify_split`, `reads_firstHalf` | **[proved]** from 3, 4 |

How `KeyOf` gives the hypotheses: `hK.shape.trace` is the `TraceKey` of stages 1 and 2;
`hE.committed` fixes one committed instance column, so `nbCommitted = 1`; the sizes of the first
half's output (`TraceRows`: one advice commitment per column, one challenge per declared challenge;
`AlgRows`: one evaluation per query of each kind, one set per product commitment) are what stage 3
indexes with. `QueriesConsistent` (`readable`) bounds the query and challenge indices of every
expression of the quotient, gates, lookups and trash alike.

## 5. Work breakdown

| Row | Lemma (stage 3 or 4) | Rests on | Status |
|---|---|---|---|
| 3a | `lagrangeTriple`: no panic (`mod.rs:511`) | `KeyShape.blinding`, `lIRange_size` | proved |
| 3b | `partiallyEvaluateIdentities`: only `logup.rs:460` | `QueriesConsistent`, `AlgRows`, `KeyGaps.perm`, `TraceKey.degree`, `.chunks` | proved (`Identities.lean`) |
| 3c | `computeLinearizationCommitment`: no panic, `QueryWf` | `TraceKey.selectors`, `KeyOf.fixed`; lockstep lists | proved |
| 3d | `collectQueries`: no panic, `QueryWf` | `KeyGaps.advice`, `.fixed`, `KeyOf.fixed`, `AlgRows`, `TraceRows` | proved |
| 4a | `phaseA`: no panic | `EnvOk.dummy`, `QueryWf`; R/15 §1.3 class (b) | proved (`MultiPrepare.lean`) |
| 4b | `phaseB`: only `kzg/mod.rs:479` | the point sets are deduplicated | proved (`MultiPrepare.lean`) |
| 4c | `phaseC`: no panic | `MSMKZG.Wf` (`Stages/OpeningMsm.lean`) | proved (`MultiPrepare.lean`) |

## 6. Changes with respect to the SPEC

None to frozen statements. `noPanic_of_gaps` is a new declaration with one more hypothesis than
T10; it does not replace T10, which stays as stated and is refuted.
