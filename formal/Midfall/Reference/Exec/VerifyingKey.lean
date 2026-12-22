import Mathlib.Algebra.Field.ZMod
import Midfall.Reference.Common.Curve
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Circuit
import Midfall.Reference.Exec.Domain
import Midfall.Reference.Exec.Error
import Midfall.Reference.Exec.Features
import Midfall.Reference.Exec.Permutation
import Midfall.Reference.Exec.Transcript

/-!
# Midfall.Reference.Exec.VerifyingKey: the verifying key and its shape conditions

## Purpose
Ports the verifying key (`proofs/src/plonk/mod.rs:61-70`) with the methods the verifier reaches,
and states the shape conditions under which the verifier's reads do not panic. Layer: Reference
(the Rust verifier as Lean functions; docs/SPEC.md §2.3, §3). Used by `Exec/Linearization`,
`Exec/Verifier`, `Exec/Native` and `Spec/Input`.

The transcript representative is taken as given. Rust's `from_parts` computes `transcript_repr`
as Blake2b-512 (personal `"Halo2-Verify-Key"`) over the version byte, `k`, the fixed and
permutation commitments in `RawBytesUnchecked` form and the `Debug` renderings of the pinned
domain and constraint system, then `F::from_uniform_bytes` of the digest
(`plonk/mod.rs:245-277`). Reproducing that means byte-exact `Debug` output of two Rust types,
which the Rust itself calls a stopgap (`plonk/mod.rs:268-270`). So the port carries
`transcriptRepr` and `csDegree` as fields supplied on import, and `fromParts` takes both as
arguments and hashes nothing (docs/port-audit.md F2).

## Main definitions
* `VerifyingKey`: the six fields in Rust's order (`plonk/mod.rs:61-70`).
* `VerifyingKey.n` (`plonk/mod.rs:80-83`), `VerifyingKey.fromParts` (`plonk/mod.rs:223-280`,
  without the hashing) and `VerifyingKey.hashInto` (`plonk/mod.rs:282-290`).
* `VerifyingKey.WellFormed`: shape conditions on a key (degree cache, domain, commitment counts,
  phase vectors, lookup chunking, the fixed-evaluation and instance-query bounds), each tied to
  the panic or misread it rules out.

## Main statements
None (definitions and two KATs checked by `#guard`).

## Proof strategy
Not applicable.

## Assumptions
The derived fields `domain`, `csDegree` and `transcriptRepr` are free inputs: nothing here ties
them to the values Rust computes (docs/port-audit.md F2). `WellFormed` is not a hypothesis of the
reference verdict (`Reference.verify`); `Spec/Supported.lean` lists it among the conditions not
yet in `Supported`.

## References
docs/SPEC.md §2.3 ("Values the reference takes as parameters"); `proofs/src/plonk/mod.rs:58-300`;
docs/port-audit.md F2, F7, F12b and the review table of `Exec/VerifyingKey.lean`. Port
conventions R1 to R10: module docstring of `Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

/-- rust: proofs/src/plonk/mod.rs:61-70 (struct VerifyingKey). Field order is
    the Rust order (rule R1). The Rust is generic in the PCS and its Commitment
    type is CS::Commitment; under rule R9's KZG instantiation that is G1, so
    the port is parameterised by G1 directly. -/
structure VerifyingKey (Fr G₁ : Type) where
  /-- rust: domain: EvaluationDomain<F> -/
  domain : EvaluationDomain Fr
  /-- rust: fixed_commitments: Vec<CS::Commitment> -/
  fixedCommitments : Array G₁
  /-- rust: permutation: permutation::VerifyingKey<F, CS> -/
  permutation : Permutation.VerifyingKey G₁
  /-- rust: cs: ConstraintSystem<F> -/
  cs : ConstraintSystem Fr
  /-- rust: cs_degree - cached maximum degree of cs, which by construction
      cannot change after construction. The cache is what makes the verifier's
      chunk arithmetic cheap, and WellFormed.csDegreeMatches is the proof that
      the cache and the recomputation agree. -/
  csDegree : Nat
  /-- rust: transcript_repr - the representative of this VK in transcripts.
      Imported, not computed: see the module docstring. -/
  transcriptRepr : Fr

/-- rust: plonk/mod.rs:80-83 (n). -/
def VerifyingKey.n {Fr G₁ : Type} (vk : VerifyingKey Fr G₁) : Nat := vk.domain.n

/-- rust: plonk/mod.rs:223-280 (from_parts). The Rust computes cs_degree and
    transcript_repr here; the port takes both as arguments (see the module docstring) and
    is otherwise the same construction. -/
def VerifyingKey.fromParts {Fr G₁ : Type} (domain : EvaluationDomain Fr)
    (fixedCommitments : Array G₁) (permutation : Permutation.VerifyingKey G₁)
    (cs : ConstraintSystem Fr) (csDegree : Nat) (transcriptRepr : Fr) :
    VerifyingKey Fr G₁ :=
  { domain, fixedCommitments, permutation, cs, csDegree, transcriptRepr }

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} [Group G₁]
  [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]

/-- rust: plonk/mod.rs:282-290 (hash_into): absorb the transcript representative
    and nothing else. The verifier calls this first (plonk/verifier.rs:70), so
    every later challenge depends on it - which is exactly why importing the
    value rather than recomputing it makes the VK binding an assumption about
    the importer, not a theorem. -/
def VerifyingKey.hashInto (vk : VerifyingKey (Fr p) G₁) : TranscriptM Unit :=
  tmCommon hashableFr vk.transcriptRepr

/-- Shape conditions on a verifying key. A malformed but parseable key can violate each of
    them; most rule out a concrete panic or misread elsewhere in the port, and the rest
    restrict the key to the supported shape. No theorem in this file uses the structure;
    `Spec/Supported.lean` lists it among the conditions not yet part of `Supported`.

  * csDegreeMatches - the cached cs_degree equals a recomputation, and the
    recomputation does not panic (`ConstraintSystem.degree` is `Except`-valued because the
    LogUp degree computation can divide by zero, `logup.rs:237`).
  * chunkLenPositive - permutation/verifier.rs:41 computes chunk_len =
    cs_degree - 2 and calls columns.chunks(chunk_len), which panics at 0 (Rust
    usize subtraction also wraps below 2). cs_degree >= 3 is what the constant
    permutation required_degree guarantees for a Rust-built CS; stated here so
    a hand-built one cannot break the read schedule.
  * domainConsistent - the domain is the one the CS implies. The second
    conjunct says the quotient degree is cs_degree - 1, which fixes how many limb
    commitments the verifier reads out of the proof (verifier.rs:288).
  * permutationCommitmentsMatch - the VK carries one sigma commitment per
    permutation column: permutation.rs:123 reads (0..argument.columns.len())
    and permutation/keygen.rs:247 pushes one per column. Rust does not notice a
    mismatch: permutation::VerifyingKey::evaluate reads one evaluation per
    commitment, and the `zip`s of `expressions` then drop the columns that have
    none. The port does the same; no verdict assumes this clause.
  * fixedCommitmentsMatch - the verifier indexes vk.fixed_commitments by the
    column indices the CS names.
  * singlePhase - no user challenge occurs (the supported shape). `parseTrace` does
    have Rust's per-phase loop (verifier.rs:112-144); the clause restricts the key, not
    the parser.
  * committedInstancesOn - the committed-instances feature is on, as the supported
    configuration requires (docs/SPEC.md §2.3); the absorb of the committed instances at
    verifier.rs:90-94 assumes it.
  * advicePhaseTotal / challengePhaseTotal - the phase vectors have the same length as the
    column and challenge counts. Without them a slot can stay unwritten; Rust then keeps
    its pre-filled `Commitment::default()` / `F::ZERO` (verifier.rs:108-110), and so does
    the port's `scatterIndexed` (docs/port-audit.md F7); `scatterIndexed_hole_is_default`
    in `Exec/Verifier.lean` is the witness.
  * lookupChunkable - every lookup's `nb_parallel_lookups_per_chunk` is defined and
    positive, so `chunkByDegree` succeeds. Neither follows from the counts above:
    `logup.rs:237` divides by a zero input degree and `rustChunks` panics on a zero chunk
    count, both static properties of the key. Stated as a decidable Bool equation so
    every witness is a computation.
  * fixedSelectorBound - `num_simple_selectors ≤ num_fixed_columns`, the no-throw
    precondition of `readFixedEvals` (`verifier.rs:400`).
  * fixedQueriesBound / simpleSelectorQueriesBound - the two counts that keep
    `listInsertAt` in range during `readFixedEvals`'s insert fold.
  * instanceRotZero - instance-query rotations are `0`, making `i32Abs minRot` and the
    instance slice window well-defined.
  * instanceQueriesBound - every instance query names an in-range instance column, so
    the readAlgebra matrix index is safe.
  * advicePhaseColumnOrder - the advice phases enumerate the advice columns in column
    order. `advicePhaseTotal` fixes only the phase vector's length; the parser's block is
    phase-indexed and `scatterIndexed` is column-indexed, so the order is a separate
    decidable key-side clause. -/
structure VerifyingKey.WellFormed (vk : VerifyingKey (Fr p) G₁) (F : Features) : Prop where
  csDegreeMatches : vk.cs.degree = .ok vk.csDegree
  chunkLenPositive : 3 ≤ vk.csDegree
  domainConsistent : vk.domain.n = 2 ^ vk.domain.k ∧
    vk.domain.quotientPolyDegree = vk.csDegree - 1
  permutationCommitmentsMatch :
    vk.permutation.commitments.size =
      vk.cs.permutation.columns.size
  fixedCommitmentsMatch : vk.fixedCommitments.size = vk.cs.numFixedColumns
  singlePhase : vk.cs.numChallenges = 0
  committedInstancesOn : F.committedInstances = true
  /-- Every advice slot is placeable. Rust `parse_trace`
      pre-fills `advice_commitments` with `CS::Commitment::default()` and zips
      `advice_column_phase` against the row (verifier.rs:108-126), so a phase
      vector shorter than `num_advice_columns` leaves the default (the identity) in
      that slot, used later as the column's commitment. The port's `scatterIndexed`
      does the same (docs/port-audit.md F7; `scatterIndexed_hole_is_default`). Rust's keygen
      cannot build such a key (`assert_phase_exists`, circuit.rs:2420-2431); the
      statements quantify over keys where the hole does not exist. -/
  advicePhaseTotal : vk.cs.adviceColumnPhase.size = vk.cs.numAdviceColumns
  /-- Every challenge slot is placeable, for the same reason, over
      `challenge_phase` / `num_challenges` (verifier.rs:110, :127-143); a hole keeps
      `F::ZERO` in Rust and in the port. -/
  challengePhaseTotal : vk.cs.challengePhase.size = vk.cs.numChallenges
  /-- **Every lookup chunks.** The verifier's read walk runs
      `LogupBatchedArgument.chunkByDegree` on every lookup
      (`verifier.rs:161` and `:188`). That function is not total: it
      panics at `logup.rs:237` when the lookup's input degree is zero (a
      division by zero) and `rustChunks` panics at `logup.rs:329` when the
      parallel-lookups count is zero. Both are static facts about the key, and
      neither follows from the fields above. Stated as a decidable Bool
      equation (success and positivity) so every witness is a computation. -/
  lookupChunkable : ∀ l ∈ vk.cs.lookups.toList,
    (match l.nbParallelLookupsPerChunk vk.csDegree with
     | .ok nb => decide (0 < nb)
     | .error _ => false) = true
  /-- **The fixed-eval read does not throw.** `readFixedEvals` reads
      `num_fixed_columns - num_simple_selectors` scalars and throws
      `Error.transcript unexpectedEof` when `numSimpleSelectors > numFixedColumns`
      (`verifier.rs:400`). `WellFormed` pins neither count against the other, so the
      read walk needs the bound explicitly. -/
  fixedSelectorBound : vk.cs.numSimpleSelectors ≤ vk.cs.numFixedColumns
  /-- **The fixed-query insert has room.** `readFixedEvals` folds
      `listInsertAt acc step.1` over the fixed queries, which panics when
      `step.1 > acc.length` (`verifier.rs:410`). The list starts at
      `numFixedColumns - numSimpleSelectors` and grows by one per simple-selector
      query, so these two counts are the no-panic precondition. -/
  fixedQueriesBound : vk.cs.fixedQueries.size ≤ vk.cs.numFixedColumns
  /-- Second half of the fixed-query bound: at most `numSimpleSelectors` of the fixed queries are
      simple, so the insert fold never outruns the list. -/
  simpleSelectorQueriesBound : vk.cs.numSimpleSelectors ≤
    (vk.cs.fixedQueries.toList.filter
      (fun q => vk.cs.hasSimpleSelectorCol q.1.index)).length
  /-- **The instance-query rotations are `0`.** This is the key-side half of
      the `i32Abs`/instance-window side conditions: with all rotations `0`,
      `minRot = maxRot = 0` and `i32Abs 0` succeeds. (The runtime half -
      `inst.size < 2^31` so the `asI32` window does not wrap - is a calldata fact,
      stated at the `readAlgebra` walk, not a key field.) -/
  instanceRotZero : ∀ q ∈ vk.cs.instanceQueries.toList, q.2.int = 0
  /-- **Every instance query names a valid instance column.**
      `readAlgebra` indexes the instance matrix as
      `instances[q.1.index - nbCommittedInstances]` (`verifier.rs:366`), a slice
      index; `parse_trace`'s column-count check is a `zip` and does not cover a
      query whose column is past `numInstanceColumns`. The interface pins the
      bound so the read walk's index is always in range (the runtime half,
      `inst.size < 2^31`, stays at the walk). -/
  instanceQueriesBound : ∀ q ∈ vk.cs.instanceQueries.toList,
    q.1.index < vk.cs.numInstanceColumns
  /-- **The advice phases enumerate the advice columns in column order.**
      The parser's advice block is phase-indexed (`phaseCols`), while the trace's
      advice commitments are column-indexed (`scatterIndexed`); `advicePhaseTotal`
      only fixes the phase vector's length, so the order is a separate decidable
      key-side clause. -/
  advicePhaseColumnOrder : vk.cs.phases.flatMap (fun ph =>
    (List.range vk.cs.numAdviceColumns).filterMap fun i =>
      if (vk.cs.adviceColumnPhase[i]?.map (fun q => q.val)) == some ph.val
      then some i else none) = List.range vk.cs.numAdviceColumns

/-! rust: plonk/mod.rs:94-108 (write), :123-135 (read), :151-192
    (read_from_cs), :217-221 (bytes_length), :294-301 (pinned), and
    permutation.rs:105-134 (the permutation VK's own serde) - not ported.
    Evidence: the binary VK serde is reached only from itself and from
    ProvingKey::read (plonk/mod.rs:409, prover side); nothing in the verifier-
    reachable set calls it, and the port takes the VK as given
    (full cs, k, omega, commitments, cs_degree, transcript_repr) rather
    than replaying the Rust byte format. read_from_cs additionally depends on
    ConstraintSystem::default plus the whole selector-conversion path, which is
    keygen-side. The pieces of a binary reader are
    already ported: SerdeFormat and byteLength (Exec/Arith), the codecs
    (Common/Codec) and the CS record (Exec/Circuit). -/

section Kats

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

-- A key over Fr 17 on the size-4 domain hand-computed in Exec/Domain (omega =
-- 13). j = 3 gives quotient_poly_degree 2, which is what cs_degree - 1 = 2
-- demands, so domainConsistent's second conjunct is exercised rather than
-- assumed. The permutation argument has no columns, so the commitment count is
-- 0 as well and the vector is legitimately empty.
def vkKats_ok : Bool :=
  match EvaluationDomain.new (F := Fr 17) fc17 3 2 with
  | .error _ => false
  | .ok dom =>
      let cs0 := ConstraintSystem.default (F := Fr 17)
      let vk : VerifyingKey (Fr 17) Nat :=
        { domain := dom, fixedCommitments := #[0, 0], permutation := ⟨#[]⟩,
          cs := { cs0 with numFixedColumns := 2 },
          csDegree := 3, transcriptRepr := 7 };
      (match vk.cs.degree with | .ok d => d == 3 | .error _ => false) &&
      dom.quotientPolyDegree == 2 && dom.n == 4 && vk.n == 4 &&
      vk.csDegree - 2 == 1 &&
      vk.permutation.commitments.size ==
        vk.cs.permutation.columns.size &&
      vk.fixedCommitments.size == vk.cs.numFixedColumns &&
      vk.cs.numChallenges == 0 &&
      (match (vk.hashInto).run (Transcript.initFromBytes Bytes.empty) with
       | .ok ((), t) => t.pos == 0 &&
         t.state == (hashableFr (p := 17)).toInput 7
       | .error _ => false)

-- hash_into absorbs exactly the 32-byte big-endian repr of transcript_repr and
-- reads nothing, so the cursor stays at 0.
def vkHashInto_kats_ok : Bool :=
  ((hashableFr (p := 17)).toInput 7).size == 32

end Kats

#guard Midfall.Halo2.vkKats_ok
#guard Midfall.Halo2.vkHashInto_kats_ok
end Midfall.Halo2
