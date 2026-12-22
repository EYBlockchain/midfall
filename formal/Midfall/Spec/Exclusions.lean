import Midfall.Reference.Accepts

/-!
# Midfall.Spec.Exclusions: the three events outside which the contract and Rust agree

## Purpose
The headline theorem (docs/SPEC.md §2.3, §2.5) reads: outside the events defined here, the
generated Solidity contract and the Rust verifier give the same verdict on a call. Each event
is a place where the two verdicts can differ by design of the current code
(docs/contract-improvements.md, A1, A2, A3). This file defines the three events, their union
`Excluded`, and the sanity lemmas a reviewer would otherwise take on trust.

Every event is stated the way `Accepts` is: on a native proof `π` and public inputs `inst`, on
the Rust verifier's own run over `π` (with the transcript hash `H`), and on the messages that
run reads. Every event takes the public-input count `ni` the contract was generated for (part
of the generator's configuration, like `F` and `acc`) and requires `inst.size = ni`, as
`Accepts` does. A2 and A3 use `Carries` (`inst` has `ni` entries, `readMsgs` reads `π` to the
end as `ms`, and `cd` is the conversion of `ms` and `inst`), which is the triple of conditions
inside `Accepts` besides the verdicts (`accepts_iff_carries`). A1 cannot, because its run stops
before the end; it is stated in prefix form on the messages read before the panic, with the
count conjunct written out. No event mentions a calldata layout or slot
list; no event mentions the contract's code. The contract's behaviour is described in the
docstrings, with citations, and is not formalised here.

Layer: Reference vocabulary, Spec placement. The namespace is `Midfall.Reference`, the
namespace of `Accepts`, because the headline theorem states `Accepts` and `Excluded` side by
side and both are about the Rust verifier. Imported by `Statements.lean`.

## Main definitions
* `prepareUpToAlgebra`, `prepareFromAlgebra`: `Verifier.prepare` cut after the evaluation
  reads (`prepare_split`), so the opening challenge `x` has a name.
* `runUpToAlgebra`, `linearizeAt`, `evalChallenge`: the first half of the Rust run on `π`, the
  `linearize` call that follows it, and the challenge `x` of that run.
* `msgsWire`: the wire bytes of a message list (the fold inside `prepareMsgs`).
* `batchPreimage`, `batchAlpha`: the contract's batching scalar `α` as the current templates
  compute it (the port's older `alphaOf`, which hashed a key digest too, was removed).
* `pairingDefect`, `batchedPairingCheck`: the target-group value whose vanishing is Rust's
  pairing equation, and the contract's combined equation.
* `Carries`: `cd` carries the native proof `π`, read as `ms`, with `ni` public inputs.
* The events: `LookupZeroDenominator` (A1), `EvalChallengeInDomain` (A2),
  `AccPairingCancels` (A3, on the building block `PairingCancelsOn`), and `Excluded`.
* Schedule hypotheses: `ReadKindsDetermined`, `ReadKindsPrefix`, `PrefixRunDetermined`.

## Main statements
* `prepare_split`, `verify_split`: the Rust run is the first half followed by the second, so
  `evalChallenge` is by construction the `x` the run uses.
* `msgsWire_eq_of_readMsgs`, `evalChallenge_msgsWire`: under the codec round trip, the
  messages read from `π` re-encode to `π`, so the message-level run is the run on `π`.
* `accepts_iff_carries`: `Accepts` in the vocabulary of the events. No hypothesis.
* `accPairingCancels_none` (sanity 1): with no accumulator configured, A3 cannot happen.
* `batchedPairingCheck_not_of_exactly_one` (sanity 2) and `accPairingCancels_both_fail`:
  for `α ≠ 0`, if exactly one of the separate equations holds the combined one fails; so A3
  means that both separate equations fail.
* `batchedPairingCheck_of_both` (sanity 3): if both separate equations hold, the combined one
  holds, for every `α`.
* `accepts_of_evalChallengeInDomain`: A2 implies `Accepts`. No hypothesis.
* `verify_of_lookupPanic`: under A1, the Rust verifier rejects the event's `π`. No hypothesis.
* `not_accepts_of_accPairingCancels` (sanity 5): A3 implies `¬ Accepts`, under the codec laws,
  `p ≤ 2^256`, `cd.size < 2^256` and the schedule hypothesis `ReadKindsDetermined`.
* `not_accepts_of_lookupZeroDenominator` (sanity 4): A1 implies `¬ Accepts`, under the same
  three and the schedule hypotheses `ReadKindsPrefix` and `PrefixRunDetermined`.
* `calldataOf_inj_of_size`, `carries_inst_eq`: bounded calldata fixes the public inputs and the
  proof bytes; `carries_count_eq`: so it fixes the public-input count of a `Carries`;
  `calldataOf_inj_of_slots`, `prefix_of_encodeContractProof`: the proof bytes fix the messages
  once their kinds are known.
* `contractLagrangeRevert_iff`: the contract's Lagrange revert condition is exactly
  `x ^ n = 1` when `ω ^ n = 1`, so A2 is the whole of that revert on accepted proofs.
* `dualMSM_check_iff`: the port's `DualMSM.check` is `rustPairingCheck` on the evaluated sides.
* `batchedPairingCheck_iff_contract`, `batchPreimage_size`, `batchAlpha_ne_zero`: the combined
  equation is the contract's, written with `[1]₂` and `-[τ]₂`; the hashed frame is `0x220`
  bytes; `α` is never zero.

The events are existentials over native proofs and are not decidable; no decidability instance
is given for them or for their building blocks. The only instance is `rustPairingCheck`'s, an
equality in the target group.

## Proof strategy
`prepare_split` unfolds `Verifier.prepare` and `verifyAlgebraicConstraints` and reassociates
the binds (`bind_assoc`); the only case split is the shape check. The pairing lemmas go through
`pairingDefect`: Rust's equation is `defect = 0`, and by bilinearity the combined equation's
defect is `defect_K + α • defect_A`; the target group is a vector space over the prime field
`ZMod p`, so `α • d = 0` forces `α = 0` or `d = 0`. The injectivity lemmas split the calldata
byte list at the proof length (read from its ABI word, below `2^256`), and invert each
fixed-width chunk with the codec law `ofEip?(toEip Q) = some Q` and the big-endian word round
trip. Sanity 4 and 5 compare the event's proof with the one `Accepts` exhibits: same `inst`,
same proof bytes, then, under the schedule hypotheses, the same messages (or prefix), so the
same failing run.

## Assumptions
None in the definitions. The theorems state theirs: `Midfall.Assumptions.G1CodecLaws E.g1` or
its round trip `E.g1.compressedRoundtrip`; `p ≤ 2^256` (a scalar fits one word);
`cd.size < 2^256` (any real calldata). Only sanity 4 and 5 carry schedule hypotheses, because
only they compare two native proofs through the calldata, and the calldata fixes the messages
only once their kinds are known (a 128-byte point and four 32-byte scalars can have the same
bytes): sanity 5 takes `ReadKindsDetermined`, sanity 4 takes `ReadKindsPrefix` and
`PrefixRunDetermined`. They are stated without layout. All three are proved for the port:
`readKindsDetermined_schedule`, `readKindsPrefix_schedule` and `prefixRunDetermined_schedule` in
`Midfall/Proofs/Algebra/Schedule/`, where `not_accepts_of_A1` and `not_accepts_of_A3` are sanity 4
and 5 without them.
Nothing is assumed of the hash `H` here; for A3 to describe the contract, `H` must model the
contract's `keccak256` opcode and the four hashed points must be the contract's exactly, two
obligations of the algebra theorem (see `AccPairingCancels`).

## References
docs/contract-improvements.md A1-A4, B1, B5, G1, G2; docs/SPEC.md §2.3, §2.5;
docs/accumulator-study.md §4.3. Rust: `proofs/src/plonk/logup.rs:447-467`,
`proofs/src/plonk/verifier.rs:302-327, 345, 649-651`, `proofs/src/plonk/mod.rs:509-515`,
`proofs/src/poly/domain.rs:448-473`, `proofs/src/poly/kzg/mod.rs:534-569`,
`proofs/src/poly/kzg/msm.rs:283-300`, `circuits/src/verifier/accumulator.rs:139-149`.
Templates (`proofs/solidity-verifier/templates/partials/verifier/`): `Lagrange.yul:5-89`,
`AssemblyHelpers.yul:127-231`, `FinalPairing.yul:1-79`, `AccumulatorHelpers.yul:214-430`;
`proofs/solidity-verifier/src/lowering/layout/mod.rs:145-160, 719`,
`proofs/solidity-verifier/src/lowering/quotient.rs:1655-1703`.
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2 Midfall.Lowering

/-! ## 1. The run, and its challenge `x` -/

section Run

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The first half of `Verifier.prepare`**, up to and including the evaluation reads
    (`plonk/verifier.rs:238-439`): parse the trace, make the one shape check of
    `verify_algebraic_constraints` (:263-265), then `Verifier.readAlgebra` (the quotient
    limbs, the squeeze of the opening challenge `x` at :304, `xn` at :326-327, and every
    evaluation read). It returns the trace and the `AlgebraRead` record, whose field `x` is the
    opening challenge.

    The body is the opening lines of `Verifier.verifyAlgebraicConstraints` with the trace
    fields named through the record. That it is the same computation is `prepare_split`, so a
    change to the port that made the two drift apart would break the build. -/
def prepareUpToAlgebra (g1 : G1Codec G₁) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (committedInstances : Array (Array G₁)) (instances : Array (Array (Array (Fr p)))) :
    TranscriptM (VerifierTrace (Fr p) G₁ × Verifier.AlgebraRead (Fr p) G₁) := do
  let trace ← parseTrace g1 feat vk committedInstances instances
  let committed := if feat.committedInstances then committedInstances
                   else arrayReplicate instances.size (#[] : Array G₁)
  if committed.isEmpty then
    throw (Fault.error Error.invalidInstances)
  let nbCommitted := (committed[0]?.map (fun r => r.size)).getD 0
  let alg ← Verifier.readAlgebra (p := p) g1 feat vk trace.permutations trace.lookups
    trace.trashcans nbCommitted instances.size instances
  pure (trace, alg)

/-- **The second half of `Verifier.prepare`** (`plonk/verifier.rs:475-651`), given the trace
    and the `AlgebraRead` record of the first half: `Verifier.linearize` (which binds
    `x := alg.x` and uses it for the Lagrange values, the identities and the opening queries),
    then `multi_prepare` with the `Error::Opening` collapse of :649-651.

    The body is the closing lines of `Verifier.verifyAlgebraicConstraints`; see
    `prepare_split`. -/
def prepareFromAlgebra (delta : Fr p) (feat : Features)
    (pcs : Pcs p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁)
    (committedInstances : Array (Array G₁)) (instances : Array (Array (Array (Fr p))))
    (trace : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) :
    TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ) := do
  let committed := if feat.committedInstances then committedInstances
                   else arrayReplicate instances.size (#[] : Array G₁)
  let queries ← StateT.lift (Verifier.linearize (p := p) (delta := delta) vk
    (adviceCommitments := trace.adviceCommitments) (committedInstances := committed)
    (y := trace.y) (beta := trace.beta) (gamma := trace.gamma) (theta := trace.theta)
    (trashChallenge := trace.trashChallenge) (challenges := trace.challenges) alg)
  let t ← StateT.get
  match (pcs.multiPrepare queries).run t with
  | .ok (guard, t2) =>
      StateT.set t2
      pure guard
  | .error (Fault.panic site) => throw (Fault.panic site)
  | .error (Fault.error _) => throw (Fault.error Error.opening)

/-- **`Verifier.prepare` is its first half followed by its second half.**

    * Statement: for all arguments, the port's `Verifier.prepare` equals
      `prepareUpToAlgebra` bound to `prepareFromAlgebra`, which receives the trace and the
      `AlgebraRead` record (with the challenge `x`) that the first half produced.
    * No hypothesis.
    * Consequence: the `x` read off `prepareUpToAlgebra` (`evalChallenge`) is the value the
      rest of `prepare` uses, because the rest receives it only through that record.
    * Used by: `verify_split`. -/
theorem prepare_split (g1 : G1Codec G₁) (delta : Fr p) (feat : Features)
    (pcs : Pcs p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁)
    (committedInstances : Array (Array G₁)) (instances : Array (Array (Array (Fr p)))) :
    Verifier.prepare g1 delta feat pcs vk committedInstances instances =
      prepareUpToAlgebra g1 feat vk committedInstances instances >>= fun ta =>
        prepareFromAlgebra delta feat pcs vk committedInstances instances ta.1 ta.2 := by
  -- Strategy: unfold both sides to binds in `StateT Transcript (Except Fault)`, reassociate,
  -- and compare after the trace is parsed; the shape check is the only branch.
  unfold Verifier.prepare Verifier.verifyAlgebraicConstraints prepareUpToAlgebra
    prepareFromAlgebra
  simp only [bind_assoc]
  congr 1
  funext trace
  generalize (if feat.committedInstances = true then committedInstances
    else arrayReplicate instances.size (#[] : Array G₁)) = committed
  split
  · simp only [bind_assoc]
    funext s
    rfl
  · simp only [bind_assoc, pure_bind]
    rfl

/-- **The wire bytes of a message list**: each point as its 48-byte compressed form, each
    scalar as its 32-byte little-endian repr, concatenated in order. This is the byte string
    the port's `prepareMsgs` (and so `verifyMsgs`) feeds to `prepare` (`prepareMsgs_eq_run`). -/
def msgsWire (E : VerifierEnv p G₁ G₂ Gₜ) (ms : List (Msg (Fr p) G₁)) : Bytes :=
  ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (msgWire E m))

/-- The committed-instance argument the Solidity shape passes to `Verifier.prepare`: one proof,
    one committed instance, the identity point (`test.rs:366-367`, as in `Reference.verify`). -/
def solCommitted : Array (Array G₁) :=
  (([[1]] : List (List G₁)).map fun r => r.toArray).toArray

/-- The instance argument the Solidity shape passes to `Verifier.prepare`: one proof, one
    public-input column holding `inst`. -/
def solInstances (inst : Array (Fr p)) : Array (Array (Array (Fr p))) :=
  (([[inst.toList]] : List (List (List (Fr p)))).map
    fun row => (row.map fun col => col.toArray).toArray).toArray

/-- **The first half of the Rust run on the native proof `π`**: `prepareUpToAlgebra` in the
    Solidity shape, from `Transcript.initWithHash H π`, which is the starting state of
    `Reference.verify` (`verify_split`). On success it returns the trace, the `AlgebraRead`
    record and the transcript after the last evaluation read. -/
def runUpToAlgebra (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    Except Fault ((VerifierTrace (Fr p) G₁ × Verifier.AlgebraRead (Fr p) G₁) × Transcript) :=
  (prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst)).run
    (Transcript.initWithHash H π)

/-- **`Verifier.linearize` as the Rust run calls it** in the Solidity shape, on the trace and
    the `AlgebraRead` record of the first half: the call at the head of `prepareFromAlgebra`
    with `prepare`'s arguments filled in. It reads nothing from the transcript. -/
def linearizeAt (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (trace : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) : Except Fault (Array (VerifierQuery (Fr p) G₁)) :=
  Verifier.linearize (p := p) (delta := E.delta) vk
    (adviceCommitments := trace.adviceCommitments)
    (committedInstances := if F.committedInstances then solCommitted
      else arrayReplicate (solInstances inst).size (#[] : Array G₁))
    (y := trace.y) (beta := trace.beta) (gamma := trace.gamma) (theta := trace.theta)
    (trashChallenge := trace.trashChallenge) (challenges := trace.challenges) alg

/-- **`Reference.verify`, split at the challenge.**

    * Statement: the Rust verifier on `π` is: run the first half (`runUpToAlgebra`); on failure
      fail with the same fault; on success with trace `tr`, record `alg` and transcript `t₁`,
      run the second half (`prepareFromAlgebra`) on `tr`, `alg` from `t₁`, require that no byte
      is left, and check the final pairing.
    * No hypothesis.
    * Reading: the second half sees the opening challenge only as `alg.x`, so `evalChallenge`
      is the challenge at which the Rust run opens the polynomials.
    * Used by: `evalChallenge_isSome_of_verify_ok`, `verify_eq_error_of_linearizeAt`. -/
theorem verify_split (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (π : Bytes) :
    verify (Gₜ := Gₜ) E H F params vk inst π =
      (match runUpToAlgebra E H F vk inst π with
      | .error e => .error e
      | .ok ((tr, alg), t₁) => do
          let (g, t) ← (prepareFromAlgebra E.delta F
            (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
            solCommitted (solInstances inst) tr alg).run t₁
          t.assertEmpty
          unless DualMSM.check g params do throw (Fault.error Error.opening)) := by
  -- Strategy: unfold `verify` down to `Verifier.prepare`, apply `prepare_split`, and
  -- distribute `StateT.run` over the bind; the case split on the first half finishes it.
  unfold verify prepare prepareWith runUpToAlgebra solCommitted solInstances
  rw [prepare_split]
  simp only [StateT.run_bind]
  cases (prepareUpToAlgebra E.g1 F vk ((([[1]] : List (List G₁)).map fun r => r.toArray).toArray)
      ((([[inst.toList]] : List (List (List (Fr p)))).map
        fun row => (row.map fun col => col.toArray).toArray).toArray)).run
      (Transcript.initWithHash H π) with
  | error e => rfl
  | ok v => rfl

/-- **The opening challenge `x` of the Rust run on `π`**: the value squeezed at
    `plonk/verifier.rs:304`, at which every polynomial is opened, read off the first half of
    the run (`runUpToAlgebra`). `none` when that first half fails (trace parse, shape check,
    or a read of `readAlgebra`); the Rust verifier then rejects. That it is the `x` the rest of
    the run uses is `verify_split`. -/
def evalChallenge (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) : Option (Fr p) :=
  match runUpToAlgebra E H F vk inst π with
  | .ok ((_, alg), _) => some alg.x
  | .error _ => none

/-- If the Rust verifier accepts `π`, its run went through the squeeze of `x`. -/
theorem evalChallenge_isSome_of_verify_ok (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes)
    (h : verify (Gₜ := Gₜ) E H F params vk inst π = .ok ()) :
    (evalChallenge E H F vk inst π).isSome := by
  rw [verify_split] at h
  unfold evalChallenge
  cases hr : runUpToAlgebra E H F vk inst π with
  | error e => rw [hr] at h; cases h
  | ok v => rfl

/-- The second half fails with the fault of `linearize` when `linearize` fails: the call is
    its first step and nothing is read before it. -/
theorem prepareFromAlgebra_run_of_linearize_error (delta : Fr p) (feat : Features)
    (pcs : Pcs p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁)
    (committedInstances : Array (Array G₁)) (instances : Array (Array (Array (Fr p))))
    (trace : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (e : Fault)
    (t : Transcript)
    (h : Verifier.linearize (p := p) (delta := delta) vk
      (adviceCommitments := trace.adviceCommitments)
      (committedInstances := if feat.committedInstances then committedInstances
        else arrayReplicate instances.size (#[] : Array G₁))
      (y := trace.y) (beta := trace.beta) (gamma := trace.gamma) (theta := trace.theta)
      (trashChallenge := trace.trashChallenge) (challenges := trace.challenges) alg
      = .error e) :
    (prepareFromAlgebra delta feat pcs vk committedInstances instances trace alg).run t
      = .error e := by
  unfold prepareFromAlgebra
  simp only [StateT.run_bind, StateT.run_lift, h]
  rfl

/-- **A run whose first half succeeds and whose `linearize` fails is rejected with that
    fault.** If `runUpToAlgebra` on `π` returns `(tr, alg)` and `linearizeAt` on them fails
    with `e`, then `verify` on `π` fails with `e`. -/
theorem verify_eq_error_of_linearizeAt (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (π : Bytes) (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (t₁ : Transcript) (e : Fault)
    (hrun : runUpToAlgebra E H F vk inst π = .ok ((tr, alg), t₁))
    (hlin : linearizeAt E F vk inst tr alg = .error e) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .error e := by
  rw [verify_split, hrun]
  simp only
  rw [prepareFromAlgebra_run_of_linearize_error (Gₜ := Gₜ) E.delta F _ vk solCommitted
    (solInstances inst) tr alg e t₁ hlin]
  rfl

/-- `prepareMsgs` is the run of `Verifier.prepare` (Solidity shape, KZG commitment scheme) on
    `msgsWire E ms` with hash `H`, then the trailing-bytes check; by `rfl`. -/
theorem prepareMsgs_eq_run (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = (do
      let (g, t) ← (Verifier.prepare E.g1 E.delta F
          (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
          solCommitted (solInstances inst)).run (Transcript.initWithHash H (msgsWire E ms))
      t.assertEmpty
      pure g) := rfl

/-- **The messages the verifier reads re-encode to the proof.**

    * Statement: if the Rust verifier reads `π` to the end as `ms` (`readMsgs = some ms`), the
      wire bytes of `ms` are `π`.
    * Hypothesis `hc`: decompressing a compressed point returns the point (the codec
      round trip of `verify_iff_msgs`). Nothing is assumed of `H`.
    * Reading: every run on `π` is the run on `msgsWire E ms`; in particular the message-level
      challenge `evalChallenge … (msgsWire E ms)` is the challenge of the run on `π`
      (`evalChallenge_msgsWire`), and `prepareMsgs` on `ms` is the run on `π`.
    * Proof: the step `hfold_of` of `verifyShape_iff_msgs_hash`, restated. -/
theorem msgsWire_eq_of_readMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes)
    (ms : List (Msg (Fr p) G₁)) (hc : E.g1.compressedRoundtrip)
    (h : readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms) : msgsWire E ms = π := by
  -- Unpack the successful read into a run of `prepare` ending at trace `t`
  -- (`readMsgs_eq_some_iff`). The run keeps the transcript invariants (`pres_prepare`,
  -- `presWidths_prepare`), so the recorded bytes are the first `t.pos` bytes of `π`
  -- (`transcript_log_concat_hash`) and the buffer is `π`. `logDispatch_recorded` turns the recorded
  -- log into `msgsWire E ms`, and the position is `π.size`.
  obtain ⟨g, t, hrun, hpos, hmap⟩ := (readMsgs_eq_some_iff E H F vk inst π ms).mp h
  have hpres := pres_prepare (p := p) (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]
  have hw : Transcript.LogWidths t :=
    presWidths_prepare (p := p) (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]
      (Transcript.initWithHash H π) t g (Transcript.LogWidths.initWithHash H π) hrun
  have hrec : t.recorded = π.extract 0 t.pos := transcript_log_concat_hash hpres H π hrun
  have hbuf : t.buffer = π := Pres.buffer hpres (Transcript.tiled_initWithHash H π) hrun
  unfold msgsWire
  rw [logDispatch_recorded (p := p) E hc t hw ms hmap, hrec]
  exact extract_whole π t.pos (by rw [hpos, hbuf])

/-- **The challenge on `π` is the challenge on the messages read from `π`.** Under the codec
    round trip, if `readMsgs = some ms` then `evalChallenge` on `msgsWire E ms` (the run the
    message-level verifier `prepareMsgs` makes) equals `evalChallenge` on `π`. -/
theorem evalChallenge_msgsWire (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes)
    (ms : List (Msg (Fr p) G₁)) (hc : E.g1.compressedRoundtrip)
    (h : readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms) :
    evalChallenge E H F vk inst (msgsWire E ms) = evalChallenge E H F vk inst π := by
  rw [msgsWire_eq_of_readMsgs E H F vk inst π ms hc h]

/-- The message-level verdict accepts only if the run reaches a final pairing input and Rust's
    pairing check accepts it. Used by sanity 5. -/
theorem prepareMsgs_of_verifyMsgs_ok (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁))
    (h : verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok ()) :
    ∃ g, prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g ∧ DualMSM.check g params = true := by
  -- Unfold `verifyMsgs` and case on `prepareMsgs`: an error propagates and contradicts `h`. On `ok
  -- g`, case on the pairing check: `true` is the claim, and `false` makes the verdict an error
  -- (`simp` reduces the bind), contradicting `h`.
  unfold verifyMsgs at h
  cases hp : prepareMsgs (Gₜ := Gₜ) E H F vk inst ms with
  | error e => rw [hp] at h; cases h
  | ok g =>
      rw [hp] at h
      refine ⟨g, rfl, ?_⟩
      cases hc : DualMSM.check g params with
      | true => rfl
      | false =>
          simp only [bind, Except.bind, hc, Bool.false_eq_true, ite_false] at h
          cases h

end Run

/-! ## 2. The pairing algebra: Rust's equation, the contract's combined equation -/

section Pairing

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The pairing defect** of two points: `e(L, s_g2) + e(R, n_g2)` in the additive form of
    the target group. Rust's pairing equation on `L`, `R` is "the defect is zero"
    (`rustPairingCheck_iff_defect`). -/
def pairingDefect (params : ParamsVerifierKZG G₁ G₂) (L R : G₁) : Additive Gₜ :=
  P.e (Additive.ofMul L) (Additive.ofMul params.sG2Prepared) +
    P.e (Additive.ofMul R) (Additive.ofMul params.nG2Prepared)

/-- Rust's pairing equation holds exactly when the defect is zero. -/
theorem rustPairingCheck_iff_defect (params : ParamsVerifierKZG G₁ G₂) (L R : G₁) :
    rustPairingCheck params L R ↔ pairingDefect params L R = 0 := by
  unfold rustPairingCheck pairingDefect
  exact toMul_eq_one

/-- **The contract's combined pairing equation**, in the orientation of Rust's
    `rustPairingCheck`: with `α` the batching scalar, `K_L, K_R` the two sides of the proof's
    final pairing input and `A_L, A_R` the two sides of the accumulator,

      `e(K_L + α·A_L, s_g2) · e(K_R + α·A_R, n_g2) = 1`,

    written multiplicatively in `G₁` (`K_L * gsmul α A_L` is `K_L + α·A_L`).

    When `n_g2 = -[1]₂` and the contract's constants are `G2_BASE = [1]₂`,
    `NEG_S_G2_BASE = -s_g2`, this is the contract's
    `e(K_R + α·A_R, [1]₂) · e(K_L + α·A_L, -[τ]₂) = 1` (`FinalPairing.yul:6-10, 79`;
    `batchedPairingCheck_iff_contract`). -/
def batchedPairingCheck (params : ParamsVerifierKZG G₁ G₂) (α : Fr p) (KL KR AL AR : G₁) :
    Prop :=
  rustPairingCheck params (KL * gsmul α AL) (KR * gsmul α AR)

/-- **The combined defect is the defect of the proof plus `α` times the defect of the
    accumulator**, by bilinearity. -/
theorem pairingDefect_batched (params : ParamsVerifierKZG G₁ G₂) (α : Fr p)
    (KL KR AL AR : G₁) :
    pairingDefect params (KL * gsmul α AL) (KR * gsmul α AR) =
      pairingDefect params KL KR + α • pairingDefect params AL AR := by
  -- Strategy: `ofMul (K * gsmul α A) = ofMul K + α • ofMul A`, then linearity of `e` in its
  -- first argument, then rearrange in the module.
  have hsm : ∀ (K A : G₁), Additive.ofMul (K * gsmul α A) =
      Additive.ofMul K + α • Additive.ofMul A := by
    intro K A
    rw [ofMul_mul]
    rfl
  unfold pairingDefect
  rw [hsm, hsm, map_add, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_add]
  abel

/-- **Sanity 3: if both separate equations hold, the combined one holds**, for every `α`.
    So the contract never rejects at its final pairing for a reason Rust's two checks accept. -/
theorem batchedPairingCheck_of_both (params : ParamsVerifierKZG G₁ G₂) (α : Fr p)
    (KL KR AL AR : G₁) (hK : rustPairingCheck params KL KR)
    (hA : rustPairingCheck params AL AR) :
    batchedPairingCheck params α KL KR AL AR := by
  unfold batchedPairingCheck
  rw [rustPairingCheck_iff_defect] at hK hA ⊢
  rw [pairingDefect_batched, hK, hA, smul_zero, add_zero]

/-- **Sanity 2: if exactly one separate equation holds, the combined one fails**, for every
    `α ≠ 0`.

    * Hypothesis `hα`: `α ≠ 0`. With `α = 0` the accumulator would drop out; the contract
      replaces a zero draw by 1 (`batchAlpha_ne_zero`).
    * What it uses of the target group: that it is a vector space over the field `ZMod p`
      (`p` prime), so `α • d = 0` forces `α = 0` or `d = 0`. The pairing interface provides
      this as `Module (ZMod p) (Additive Gₜ)` with `Fact p.Prime`; `PrimeOrderWith Gₜ p` is
      not needed. -/
theorem batchedPairingCheck_not_of_exactly_one (params : ParamsVerifierKZG G₁ G₂) (α : Fr p)
    (hα : α ≠ 0) (KL KR AL AR : G₁)
    (h : (rustPairingCheck params KL KR ∧ ¬ rustPairingCheck params AL AR) ∨
      (¬ rustPairingCheck params KL KR ∧ rustPairingCheck params AL AR)) :
    ¬ batchedPairingCheck params α KL KR AL AR := by
  unfold batchedPairingCheck
  simp only [rustPairingCheck_iff_defect] at h ⊢
  rw [pairingDefect_batched]
  rcases h with ⟨hK, hA⟩ | ⟨hK, hA⟩
  · rw [hK, zero_add]
    exact smul_ne_zero hα hA
  · rw [hA, smul_zero, add_zero]
    exact hK

/-- **A cancelling combined equation means both separate equations fail** (for `α ≠ 0`):
    the combined equation holds and the two do not both hold, so by sanity 2 and 3 neither
    holds. This is the reading of A3: two bad equations whose defects cancel,
    `defect_K = -α · defect_A`. -/
theorem batched_cancels_both_fail (params : ParamsVerifierKZG G₁ G₂) (α : Fr p) (hα : α ≠ 0)
    (KL KR AL AR : G₁) (hB : batchedPairingCheck params α KL KR AL AR)
    (hn : ¬ (rustPairingCheck params KL KR ∧ rustPairingCheck params AL AR)) :
    ¬ rustPairingCheck params KL KR ∧ ¬ rustPairingCheck params AL AR := by
  by_cases hK : rustPairingCheck params KL KR <;>
    by_cases hA : rustPairingCheck params AL AR
  · exact absurd ⟨hK, hA⟩ hn
  · exact absurd hB
      (batchedPairingCheck_not_of_exactly_one params α hα KL KR AL AR (Or.inl ⟨hK, hA⟩))
  · exact absurd hB
      (batchedPairingCheck_not_of_exactly_one params α hα KL KR AL AR (Or.inr ⟨hK, hA⟩))
  · exact ⟨hK, hA⟩

/-- **The combined equation is the contract's.**

    * Statement: when `n_g2 = g2⁻¹`, `batchedPairingCheck` holds exactly when
      `e(K_R + α·A_R, g2) + e(K_L + α·A_L, s_g2⁻¹) = 0`, i.e. the contract's
      `ec_pairing(PAIRING_RHS, PAIRING_LHS)`: `e(arg0, G2_BASE) · e(arg1, NEG_S_G2_BASE) = 1`
      (`FinalPairing.yul:65-79`, `AssemblyHelpers.yul:211-231`) with `arg0 = K_R + α·A_R`,
      `arg1 = K_L + α·A_L`, `G2_BASE = g2`, `NEG_S_G2_BASE = s_g2⁻¹`.
    * Hypothesis `hn`: Rust's parameters store `-[1]₂` as `n_g2` (as in
      `rustPairingCheck_iff_spec`).
    * Does not say: that the contract's constants `G2_BASE` and `NEG_S_G2_BASE` are `g2` and
      `s_g2⁻¹`; that is a fact about the generated constants, owed by the headline proof. -/
theorem batchedPairingCheck_iff_contract (params : ParamsVerifierKZG G₁ G₂) (g2 : G₂)
    (hn : params.nG2Prepared = g2⁻¹) (α : Fr p) (KL KR AL AR : G₁) :
    batchedPairingCheck params α KL KR AL AR ↔
      P.e (Additive.ofMul (KR * gsmul α AR)) (Additive.ofMul g2) +
        P.e (Additive.ofMul (KL * gsmul α AL)) (Additive.ofMul params.sG2Prepared⁻¹) = 0 := by
  -- Strategy: `rustPairingCheck_iff_spec` turns the left side into `e(X, s) = e(Y, g2)`, and
  -- `e(X, s⁻¹) = -e(X, s)` by linearity in the second argument.
  unfold batchedPairingCheck
  rw [rustPairingCheck_iff_spec params g2 hn]
  have hneg : ∀ X : G₁, P.e (Additive.ofMul X) (Additive.ofMul params.sG2Prepared⁻¹) =
      -P.e (Additive.ofMul X) (Additive.ofMul params.sG2Prepared) := by
    intro X
    rw [ofMul_inv, map_neg]
  rw [hneg, ← sub_eq_add_neg, sub_eq_zero, eq_comm]

/-- **The port's `DualMSM.check` is Rust's pairing equation on the evaluated sides**: it
    accepts the final pairing input `g` exactly when `rustPairingCheck` holds on
    `g.left.eval` and `g.right.eval`. This is what lets A3 speak of `K_L = g.left.eval` and
    `K_R = g.right.eval`. -/
theorem dualMSM_check_iff (g : DualMSM (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂) :
    DualMSM.check g params = true ↔ rustPairingCheck params g.left.eval g.right.eval := by
  unfold DualMSM.check rustPairingCheck
  exact decideBool_iff _

/-- The pairing equation is decidable: equality in the target group is decidable through the
    pairing interface (`AdmissiblePairing.decEqGₜ`). -/
instance rustPairingCheck.decidable (params : ParamsVerifierKZG G₁ G₂) (L R : G₁) :
    Decidable (rustPairingCheck params L R) := by
  unfold rustPairingCheck
  exact P.decEqGₜ _ _

end Pairing

/-! ## 3. The batching scalar -/

section Alpha

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

/-- **The 544-byte frame the contract hashes into `α`** (`FinalPairing.yul:16-27`): the domain
    tag word, then the EIP-2537 forms of `K_R`, `K_L`, `A_R`, `A_L`, in that order (right
    before left on both pairs).

    * The tag word is the port's `accPairingBatchDomainTag`, the 29-byte literal
      `0x70616972696e672d62617463682d6163632d6b7a670000000000000000`
      (`layout/mod.rs:149-150`) stored by `mstore` as a 32-byte big-endian word: three zero
      bytes, the 21 ASCII bytes of `pairing-batch-acc-kzg`, eight zero bytes.
    * The offsets are `layout/mod.rs:152-158` (`0x20`, `0xa0`, `0x120`, `0x1a0`) and the length
      `PAIRING_BATCH_HASH_BYTES = 0x20 + 4·0x80 = 0x220` (`layout/mod.rs:160`, asserted at
      :719); `batchPreimage_size`.
    * `K_L` is the content of `PAIRING_LHS_MPTR`, the side Rust pairs with `s_g2` (the
      `left` of the `DualMSM`, `π` at `kzg/mod.rs:555`); `K_R` is `PAIRING_RHS_MPTR`, the
      `right` (`final_com + x3·π`, :556-558). `A_L` is `ACC_LHS_MPTR`, `A_R` is
      `ACC_RHS_MPTR` (`AccumulatorHelpers.yul:260-300, 336-423`).
    * There is no verifying-key digest in it; the port's older `alphaOf` had one, and was
      removed 2026-12-21. -/
def batchPreimage (codec : G1Codec G₁) (KL KR AL AR : G₁) : Bytes :=
  wordToBytesBE accPairingBatchDomainTag ++ codec.toEip KR ++ codec.toEip KL ++
    codec.toEip AR ++ codec.toEip AL

/-- **The contract's batching scalar `α`** (`FinalPairing.yul:27-28`):
    `keccak256(frame) mod r`, replaced by 1 when it is 0. The hash is the parameter `H`, the
    same one the transcript uses; `frOfDigest` is the reduction modulo the scalar modulus. -/
def batchAlpha (H : Hash) (codec : G1Codec G₁) (KL KR AL AR : G₁) : Fr p :=
  let a := frOfDigest (p := p) (H (batchPreimage codec KL KR AL AR))
  if a = 0 then 1 else a

/-- `α` is never zero. -/
theorem batchAlpha_ne_zero (H : Hash) (codec : G1Codec G₁) (KL KR AL AR : G₁) :
    batchAlpha (p := p) H codec KL KR AL AR ≠ 0 := by
  unfold batchAlpha
  dsimp only
  split
  · exact one_ne_zero
  · assumption

/-- The frame is `0x220` bytes when the codec writes 128-byte points. -/
theorem batchPreimage_size [Group G₁] (codec : G1Codec G₁)
    (hc : Midfall.Assumptions.G1CodecLaws codec) (KL KR AL AR : G₁) :
    (batchPreimage codec KL KR AL AR).size = 0x220 := by
  unfold batchPreimage wordToBytesBE
  simp only [ByteArray.size_append, natToBytesBE_size, hc.eipWidth, g1EipWidth]

end Alpha

/-! ## 4. The three events -/

section Events

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **`cd` carries the native proof `π`**: there are exactly `ni` public inputs `inst`
    (`inst.size = ni`, the count the contract was generated for), and `cd` is the conversion of
    the native proof `π` with public inputs `inst`, whose messages, as the Rust verifier itself
    reads them (`readMsgs`), are `ms`. This is the triple of conditions under the existential
    of `Accepts` besides the two verdicts (`accepts_iff_carries`): together it is what Rust's
    `encode_calldata`, configured with `ni` public inputs, needs to output `cd`. The events A2
    and A3 use the same triple, so that their message list is validated by the verifier's own
    reader, their count is the contract's, and no calldata layout is needed. -/
def Carries (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (ni : Nat) (cd π : Bytes) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) : Prop :=
  inst.size = ni ∧
    readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms ∧
    cd = calldataOf E.g1 ms (inst.toList.map frWord)

/-- **The verdict in the vocabulary of the events.** `Accepts` with count `ni` holds exactly
    when some native proof `π` with public inputs `inst` and messages `ms` is carried by `cd`
    with count `ni` (so `inst.size = ni`), the Rust verifier accepts `π`, and the accumulator in
    `inst` passes Rust's check. No hypothesis: this is the unfolding of `repack`; the count
    conjunct moves from `Accepts` into `Carries` unchanged. -/
theorem accepts_iff_carries (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) :
    Accepts E H F params vk ni acc cd ↔
      ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
        Carries (Gₜ := Gₜ) E H F vk ni cd π inst ms ∧
        verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ∧
        accumulatorOk E params vk acc inst := by
  -- Unfold `Accepts`, `Carries` and `repack`. Forward: case on the message read `readMsgs`; `none`
  -- makes the repack fail, and `some ms` gives the carried proof with those messages. Backward: the
  -- carried read rebuilds the repack by `Option.map_some`.
  unfold Accepts Carries repack
  constructor
  · rintro ⟨π, inst, hn, hv, hr, ha⟩
    cases hm : readMsgs (Gₜ := Gₜ) E H F vk inst π with
    | none => rw [hm] at hr; cases hr
    | some ms =>
        rw [hm, Option.map_some, Option.some.injEq] at hr
        exact ⟨π, inst, ms, ⟨hn, hm, hr.symm⟩, hv, ha⟩
  · rintro ⟨π, inst, ms, ⟨hn, hm, rfl⟩, hv, ha⟩
    exact ⟨π, inst, hn, hv, by rw [hm, Option.map_some], ha⟩

/-- The panic site of the lookup inversion, as the port names it: the line of
    `product * f.invert().unwrap()` in `proofs/src/plonk/logup.rs`. -/
def lookupInvertSite : String := "proofs/src/plonk/logup.rs:460"

/-- **A1. A lookup input has a zero denominator** (prefix form).

    * Event: there are a native proof `π`, public inputs `inst` and message lists `ms₁`, `ms₂`
      such that there are exactly `ni` public inputs (`inst.size = ni`, the count the contract
      was generated for, as in `Accepts`); the first half of the Rust run on `π`
      (`runUpToAlgebra`: trace, shape check, all evaluation reads) succeeds with `(tr, alg)`
      and transcript `t₁`; the messages logged in `t₁` decode (`logDispatch`, the decoding
      `readMsgs` uses) to `ms₁`; `linearizeAt` on `tr`, `alg` panics at `logup.rs:460`; and
      `cd` is the conversion of `ms₁ ++ ms₂` with `inst`. In words: the Rust verifier reads
      `ms₁` and then panics at the inversion; the calldata carries `ms₁` followed by whatever
      it would have read next.
      In the port the panic is raised in `Logup.expressions` (`Exec/Logup.lean:281`), reached
      from `partiallyEvaluateIdentities` in `Verifier.linearize`. Reading the port's code (not
      a theorem): it is raised when, for some lookup and some chunk paired with a helper
      evaluation (the zip at `logup.rs:448-451` truncates), some compressed input satisfies
      `f_j(x) + β = 0` and no earlier fault has stopped the run; the port raises the string at
      one place only (checked by search).
    * Rust: `logup.rs:458-461` computes each partial product as `product * f.invert().unwrap()`
      and panics on `f + β = 0` (line 460), so the verifier rejects (`verify_of_lookupPanic`).
    * Contract: the native lookup block builds each partial product as prefix times suffix,
      with no inversion and no zero test (`src/lowering/quotient.rs:1655-1703`), so it goes on
      and returns a verdict.
    * Difference: the contract may accept where Rust rejects; never the other way.
    * Removed by: a revert in the contract when a chunk's denominator product is zero, or a
      zero-safe partial product in Rust (contract-improvements A1).

    Why the prefix form: the run fails before it has read everything, so `readMsgs` is
    `none` and `Carries` cannot be used; its count conjunct is written out instead. `ms₂` is
    unconstrained on purpose, because the Rust run never reads it. This is not an
    over-exclusion: nothing in the event depends on `ms₂` except that `cd` encodes it, and a
    call whose tail the contract cannot parse is rejected by both sides. It is exactly right
    when the kinds of the messages the verifier reads do not depend on the data
    (`ReadKindsPrefix`) and the first half of the run depends only on the messages it consumed
    (`PrefixRunDetermined`). Both are proved for the port, so every call in A1, of a size that
    calldata can have, is rejected by Rust (`not_accepts_of_A1`, from
    `not_accepts_of_lookupZeroDenominator`). -/
def LookupZeroDenominator (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (ni : Nat) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)) (ms₁ ms₂ : List (Msg (Fr p) G₁))
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript),
    inst.size = ni ∧
    runUpToAlgebra E H F vk inst π = .ok ((tr, alg), t₁) ∧
    t₁.log.toList.mapM (logDispatch E) = some ms₁ ∧
    linearizeAt E F vk inst tr alg = .error (Fault.panic lookupInvertSite) ∧
    cd = calldataOf E.g1 (ms₁ ++ ms₂) (inst.toList.map frWord)

/-- **A2. The Rust verifier accepts a proof whose evaluation challenge lies in the domain.**

    * Event: `cd` carries a native proof `π` with `ni` public inputs `inst` (`Carries`), the Rust
      verifier accepts `π` and the accumulator in `inst`, and the opening challenge `x` of the
      run on `π` (`evalChallenge`, the squeeze at `plonk/verifier.rs:304`) satisfies
      `x ^ n = 1`, `n = vk.n` the domain size (`2^k`). When `ω` is a primitive `n`-th root of
      unity these `x` are the powers of `ω` (a standard fact, not proved here). This is the
      only event on which the Rust verifier accepts and the contract rejects
      (`accepts_of_evalChallengeInDomain`).
    * Rust: `l_i_range` (`poly/domain.rs:448-473`, called at `verifier.rs:345` and
      `mod.rs:510`) inverts the `x - ω^i` with `batch_invert` (:463), which leaves a zero as
      zero, and multiplies by `xn - 1 = 0`; nothing fails there and the run goes on. The
      `(xn - 1).invert().unwrap()` at `verifier.rs:450` is inside the
      `solidity-verifier-trace` feature and is not on this path.
    * Contract: `Lagrange.yul:15-34` puts into `batch_invert` (`AssemblyHelpers.yul:127-209`)
      the denominators `x - ω^i` for the `num_instances + num_neg_lagranges` rotations it needs,
      starting at `ω^{-L}`, and then `x^n - 1`; `batch_invert` fails on a zero input and the
      block reverts (`Lagrange.yul:89`). Since `x^n - 1` is always an input, it reverts exactly
      when `x^n = 1`, whatever the rotation set (`contractLagrangeRevert_iff`).
    * Difference: the contract rejects where Rust accepts.
    * Removed by: an explicit rejection of `x^n = 1` in the Rust verifier
      (contract-improvements A2).

    Narrowed to accepted proofs: where Rust rejects and the contract reverts the verdicts
    already agree, so those calls need no exclusion. -/
def EvalChallengeInDomain (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    Carries (Gₜ := Gₜ) E H F vk ni cd π inst ms ∧
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ∧
    accumulatorOk E params vk acc inst ∧
    ∃ x, evalChallenge E H F vk inst π = some x ∧ x ^ vk.n = 1

/-- **The batched pairing cancels on `(inst, ms)`**, the building block of A3: an accumulator
    is configured (`acc = some enc`); the message-level Rust run on `(inst, ms)` produces its
    final pairing input `g` (`prepareMsgs = ok g`); the public inputs read as an accumulator
    `a` (`readAcc`); and, with `K_L = g.left.eval`, `K_R = g.right.eval`, `A_L, A_R` the sides
    of `a` evaluated with `selfVkFixedBases vk`, and `α = batchAlpha H E.g1 K_L K_R A_L A_R`,
    the contract's combined equation holds while Rust's two separate equations do not both
    hold. -/
def PairingCancelsOn (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (acc : Option AccumulatorEncoding) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    Prop :=
  match acc with
  | none => False
  | some enc =>
      match prepareMsgs (Gₜ := Gₜ) E H F vk inst ms,
          readAcc (G₂ := G₂) (Gₜ := Gₜ) E.g1 vk enc inst with
      | .ok g, some a =>
          let fb := selfVkFixedBases (P := P) vk
          let KL := g.left.eval
          let KR := g.right.eval
          let AL := a.lhs.eval fb
          let AR := a.rhs.eval fb
          batchedPairingCheck params (batchAlpha H E.g1 KL KR AL AR) KL KR AL AR ∧
            ¬ (rustPairingCheck params KL KR ∧ rustPairingCheck params AL AR)
      | _, _ => False

/-- **A3. The batched accumulator pairing cancels.**

    * Event: `cd` carries a native proof `π` with `ni` public inputs `inst` and messages `ms`
      (`Carries`), and `PairingCancelsOn` holds on `(inst, ms)`: an accumulator is configured,
      the contract's combined equation with `α = batchAlpha …` holds, and Rust's two separate
      equations do not both hold (then both fail, `accPairingCancels_both_fail`).
    * Rust: two separate checks: `DualMSM::check` on the proof (`poly/kzg/msm.rs:283-300`;
      `dualMSM_check_iff`) and `Accumulator::check` on the accumulator
      (`circuits/src/verifier/accumulator.rs:139-149`, `accumulatorOk`). It rejects when either
      fails.
    * Contract: one check of the combined equation with `α` drawn by hashing the four points
      (`FinalPairing.yul:14-79`).
    * Difference: the contract may accept where Rust rejects; it never rejects where both
      separate checks hold (`batchedPairingCheck_of_both`).
    * Removed by: two separate pairing calls in the contract (contract-improvements A3).

    Sides and signs: the `DualMSM` has `left = π` paired with `s_g2 = [τ]₂` and
    `right = final_com + x3·π` paired with `n_g2 = -[1]₂` (`kzg/mod.rs:540-558`). The contract
    stores `π` at `PAIRING_LHS_MPTR`, the combined point at `PAIRING_RHS_MPTR`, and checks
    `e(RHS, [1]₂) · e(LHS, -[τ]₂) = 1` (`FinalPairing.yul:65-79`), the same equation with both
    signs flipped; so `K_L ↦ PAIRING_LHS`, `K_R ↦ PAIRING_RHS`, and likewise
    `A_L ↦ ACC_LHS_MPTR`, `A_R ↦ ACC_RHS_MPTR` (`batchedPairingCheck_iff_contract`).

    Obligations of the algebra theorem, for this event to describe the contract's `α`: the
    hash `H` must be the model of the contract's `keccak256` opcode (the contract does not use
    the transcript's hash function, it uses the opcode); and the four points the contract
    hashes must be exactly these group elements, not merely equal up to sign. -/
def AccPairingCancels (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    Carries (Gₜ := Gₜ) E H F vk ni cd π inst ms ∧ PairingCancelsOn E H F params vk acc inst ms

/-- **The excluded calls**: A1, A2 or A3 holds on `cd`, for a contract generated for `ni`
    public inputs. The headline theorem says the contract and the Rust verifier agree on every
    call outside this set. Each event carries its own existential over a native proof with
    exactly `ni` public inputs; none mentions a calldata layout. -/
def Excluded (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  LookupZeroDenominator (Gₜ := Gₜ) E H F vk ni cd ∨
    EvalChallengeInDomain E H F params vk ni acc cd ∨
    AccPairingCancels E H F params vk ni acc cd

/-! ### Sanity lemmas on the events -/

/-- **Sanity 1: with no accumulator configured, A3 cannot happen**, whatever the count `ni`. -/
theorem accPairingCancels_none (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat) (cd : Bytes) :
    ¬ AccPairingCancels E H F params vk ni none cd := by
  rintro ⟨_, _, _, _, h⟩
  exact h

/-- **The building block of A3 means both separate equations fail.** -/
theorem pairingCancelsOn_both_fail (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (enc : AccumulatorEncoding)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (h : PairingCancelsOn E H F params vk (some enc) inst ms) :
    ∃ (g : DualMSM (Fr p) G₁ G₂ Gₜ) (a : KzgAcc (Fr p) G₁ G₂ Gₜ),
      prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g ∧
      readAcc (G₂ := G₂) (Gₜ := Gₜ) E.g1 vk enc inst = some a ∧
      ¬ rustPairingCheck params g.left.eval g.right.eval ∧
      ¬ rustPairingCheck params (a.lhs.eval (selfVkFixedBases (P := P) vk))
        (a.rhs.eval (selfVkFixedBases (P := P) vk)) := by
  -- Unfold `PairingCancelsOn` and case on `prepareMsgs` and on `readAcc`; the failing branches make
  -- the event `False`. When both succeed, the event says the batched check cancels while the batch
  -- coefficient is non-zero (`batchAlpha_ne_zero`), and `batched_cancels_both_fail` turns that into
  -- the failure of both separate equations.
  dsimp only [PairingCancelsOn] at h
  cases hp : prepareMsgs (Gₜ := Gₜ) E H F vk inst ms with
  | error e => rw [hp] at h; exact absurd h id
  | ok g =>
      cases ha : readAcc (G₂ := G₂) (Gₜ := Gₜ) E.g1 vk enc inst with
      | none => rw [hp, ha] at h; exact absurd h id
      | some a =>
          rw [hp, ha] at h
          obtain ⟨hB, hn⟩ := h
          exact ⟨g, a, rfl, rfl, batched_cancels_both_fail params _ (batchAlpha_ne_zero _ _ _ _ _ _)
            _ _ _ _ hB hn⟩

/-- **A3 means both of Rust's separate equations fail**, on the proof it carries (with its `ni`
    public inputs). -/
theorem accPairingCancels_both_fail (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (enc : AccumulatorEncoding) (cd : Bytes)
    (h : AccPairingCancels E H F params vk ni (some enc) cd) :
    ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
      (g : DualMSM (Fr p) G₁ G₂ Gₜ) (a : KzgAcc (Fr p) G₁ G₂ Gₜ),
      Carries (Gₜ := Gₜ) E H F vk ni cd π inst ms ∧
      prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g ∧
      readAcc (G₂ := G₂) (Gₜ := Gₜ) E.g1 vk enc inst = some a ∧
      ¬ rustPairingCheck params g.left.eval g.right.eval ∧
      ¬ rustPairingCheck params (a.lhs.eval (selfVkFixedBases (P := P) vk))
        (a.rhs.eval (selfVkFixedBases (P := P) vk)) := by
  obtain ⟨π, inst, ms, hc, hp⟩ := h
  obtain ⟨g, a, h1, h2, h3, h4⟩ := pairingCancelsOn_both_fail E H F params vk enc inst ms hp
  exact ⟨π, inst, ms, g, a, hc, h1, h2, h3, h4⟩

/-- **A2 implies that the Rust verifier accepts the calldata**, with the same count `ni`. No
    hypothesis. -/
theorem accepts_of_evalChallengeInDomain (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes)
    (h : EvalChallengeInDomain E H F params vk ni acc cd) :
    Accepts E H F params vk ni acc cd := by
  obtain ⟨π, inst, ms, hc, hv, ha, -⟩ := h
  exact (accepts_iff_carries E H F params vk ni acc cd).mpr ⟨π, inst, ms, hc, hv, ha⟩

/-- **Under A1, the Rust verifier rejects the native proof of the event**: `verify` on `π`
    fails with the panic at `logup.rs:460`. No hypothesis. -/
theorem verify_of_lookupPanic (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (π : Bytes) (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (t₁ : Transcript) (hrun : runUpToAlgebra E H F vk inst π = .ok ((tr, alg), t₁))
    (hlin : linearizeAt E F vk inst tr alg = .error (Fault.panic lookupInvertSite)) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .error (Fault.panic lookupInvertSite) :=
  verify_eq_error_of_linearizeAt E H F params vk inst π tr alg t₁ _ hrun hlin

/-- **The contract's Lagrange revert condition is `x ^ n = 1`.**

    * Statement: in a field, if `ω ^ n = 1`, then "`x^n - 1 = 0`, or `x - ω^i = 0` for one of
      the integer exponents `i` in `S`" holds exactly when `x ^ n = 1`. The left side is the
      condition under which `batch_invert` fails in `Lagrange.yul:15-34` (the denominators are
      `x - ω^i` for `i` from `-L` upward, then `x^n - 1`), assuming `batch_invert` fails exactly
      on a zero input (contract-improvements G2).
    * Reading: the event of A2 is exactly the Lagrange revert, whatever set of rotations the
      contract needs. -/
theorem contractLagrangeRevert_iff {K : Type} [Field K] (x ω : K) (n : ℕ) (hω : ω ^ n = 1)
    (S : List ℤ) :
    (x ^ n - 1 = 0 ∨ ∃ i ∈ S, x - ω ^ i = 0) ↔ x ^ n = 1 := by
  constructor
  · rintro (h | ⟨i, -, h⟩)
    · exact sub_eq_zero.mp h
    · rw [sub_eq_zero.mp h, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω,
        one_zpow]
  · intro h
    exact Or.inl (sub_eq_zero.mpr h)

end Events

/-! ## 5. The calldata fixes the inputs, the proof bytes, and messages of known kinds -/

section Injective

open Midfall.Generator (bytesToNats bytesFromNats toU256BeBytes)

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Every entry of `bytesToNats b` is a byte. -/
theorem bytesToNats_lt (b : Bytes) : ∀ n ∈ bytesToNats b, n < 256 := by
  intro n hn
  unfold bytesToNats at hn
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hn
  exact u.toNat_lt

/-- `bytesToNats` is injective. -/
theorem bytesToNats_inj {a b : Bytes} (h : bytesToNats a = bytesToNats b) : a = b := by
  rw [← bytesFromNats_bytesToNats a, ← bytesFromNats_bytesToNats b, h]

/-- A 32-byte big-endian word determines a value below `2^256`. -/
theorem natToBytesBE_32_inj {v w : ℕ} (hv : v < 2 ^ 256) (hw : w < 2 ^ 256)
    (h : natToBytesBE v 32 = natToBytesBE w 32) : v = w := by
  have := congrArg bytesToNatBE h
  rw [bytesToNatBE_natToBytesBE, bytesToNatBE_natToBytesBE,
    Nat.mod_eq_of_lt (by simpa using hv), Nat.mod_eq_of_lt (by simpa using hw)] at this
  exact this

/-- `toU256BeBytes` is injective below `2^256`. -/
theorem toU256BeBytes_inj {v w : ℕ} (hv : v < 2 ^ 256) (hw : w < 2 ^ 256)
    (h : toU256BeBytes v = toU256BeBytes w) : v = w :=
  natToBytesBE_32_inj hv hw (bytesToNats_inj h)

/-- The instance tail of the calldata determines the instance words. -/
theorem flatMap_toU256_inj : ∀ (l₁ l₂ : List Word256),
    l₁.flatMap (fun w => toU256BeBytes w.toNat) = l₂.flatMap (fun w => toU256BeBytes w.toNat) →
    l₁ = l₂
  | [], [], _ => rfl
  | [], w :: ws, h => by
      have := congrArg List.length h
      -- Induction on both lists by the equation compiler. Lists of different lengths have encodings
      -- of different lengths (`flatMap_toU256_length`). For two non-empty lists, split the
      -- encodings after the first 32 bytes (`List.append_inj`): the heads have equal encodings, so
      -- equal values (`toU256BeBytes_inj`), and the tails are equal by the recursive call.
      rw [flatMap_toU256_length, flatMap_toU256_length] at this
      simp at this
  | w :: ws, [], h => by
      have := congrArg List.length h
      rw [flatMap_toU256_length, flatMap_toU256_length] at this
      simp at this
  | w :: ws, w' :: ws', h => by
      rw [List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [toU256BeBytes_length, toU256BeBytes_length])
      have hw : w = w' := BitVec.eq_of_toNat_eq
        (toU256BeBytes_inj w.isLt w'.isLt h1)
      rw [hw, flatMap_toU256_inj ws ws' h2]

/-- `frWord` is injective when a scalar fits one word. -/
theorem frWord_inj (hp : p ≤ 2 ^ 256) {x y : Fr p} (h : frWord x = frWord y) : x = y := by
  have hx : x.val < 2 ^ 256 := lt_of_lt_of_le (ZMod.val_lt x) hp
  have hy : y.val < 2 ^ 256 := lt_of_lt_of_le (ZMod.val_lt y) hp
  have := congrArg BitVec.toNat h
  unfold frWord at this
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact ZMod.val_injective p this

variable {G : Type} [Group G]

/-- One message's contract bytes determine the message, among messages of one slot. -/
theorem msgContractBytes_inj (c : G1Codec G) (hc : Midfall.Assumptions.G1CodecLaws c)
    (hp : p ≤ 2 ^ 256) {m m' : Msg (Fr p) G} (hs : Msg.slot m = Msg.slot m')
    (h : bytesToNats (msgContractBytes c m) = bytesToNats (msgContractBytes c m')) :
    m = m' := by
  -- Equal byte lists give equal byte arrays (`bytesToNats_inj`). Case on both messages; mixed kinds
  -- contradict `hs`. Two G1 messages: decode both encodings with the codec (`ofEip_toEip`). Two
  -- scalars: the 32-byte encodings of their values are equal, so the values are equal
  -- (`natToBytesBE_32_inj`, both below `p ≤ 2^256`), and `ZMod.val_injective` finishes.
  have hb := bytesToNats_inj h
  cases m with
  | g1 Q =>
      cases m' with
      | g1 Q' =>
          have h2 := congrArg c.ofEip? hb
          simp only [msgContractBytes, hc.ofEip_toEip, Option.some.injEq] at h2
          rw [h2]
      | fr _ => cases hs
  | fr s =>
      cases m' with
      | g1 _ => cases hs
      | fr s' =>
          simp only [msgContractBytes, frToInputBE] at hb
          have hv := natToBytesBE_32_inj (lt_of_lt_of_le (ZMod.val_lt s) hp)
            (lt_of_lt_of_le (ZMod.val_lt s') hp) hb
          rw [ZMod.val_injective p hv]

/-- The size of one message's contract bytes depends only on its slot. -/
theorem msgContractBytes_size (c : G1Codec G) (hc : Midfall.Assumptions.G1CodecLaws c)
    {m m' : Msg (Fr p) G} (hs : Msg.slot m = Msg.slot m') :
    (msgContractBytes c m).size = (msgContractBytes c m').size := by
  cases m <;> cases m' <;> cases hs
  · simp only [msgContractBytes, hc.eipWidth]
  · simp only [msgContractBytes, frToInputBE, natToBytesBE_size]

/-- **The proof region determines the messages, among lists of one slot shape.** -/
theorem encodeContractProof_inj (c : G1Codec G) (hc : Midfall.Assumptions.G1CodecLaws c)
    (hp : p ≤ 2 ^ 256) : ∀ (ms ms' : List (Msg (Fr p) G)),
    ms.map Msg.slot = ms'.map Msg.slot →
    bytesToNats (encodeContractProof c ms) = bytesToNats (encodeContractProof c ms') →
    ms = ms'
  | [], [], _, _ => rfl
  | [], _ :: _, hs, _ => by cases hs
  | _ :: _, [], hs, _ => by cases hs
  | m :: ms, m' :: ms', hs, h => by
      simp only [List.map_cons, List.cons.injEq] at hs
      rw [encodeContractProof_cons, encodeContractProof_cons, bytesToNats_append,
        bytesToNats_append] at h
      obtain ⟨h1, h2⟩ := List.append_inj h
        (by rw [bytesToNats_length, bytesToNats_length, msgContractBytes_size c hc hs.1])
      rw [msgContractBytes_inj c hc hp hs.1 h1, encodeContractProof_inj c hc hp ms ms' hs.2 h2]

/-- **The calldata determines the messages and the public inputs, among message lists of one
    slot shape.**

    * Statement: if two message lists of the same slot shape (`g1` or `fr` at each position)
      and two public-input arrays give the same `calldataOf`, they are equal.
    * Hypotheses: `hc`, the codec laws (`toEip` is undone by `ofEip?`, and it writes 128 bytes);
      `hp`, a scalar fits one 32-byte word.
    * Does not say: anything about two lists of different shapes. Without `hshape` the statement
      is not available: a 128-byte point and four 32-byte scalars can have the same bytes (the
      first word of an EIP-2537 point is below `2^128`), so `calldataOf` alone does not fix the
      shape.
    * Not used by the sanity lemmas, which use its two halves (`calldataOf_inj_of_size`,
      `encodeContractProof_inj`); kept as the one-line statement of what the calldata fixes. -/
theorem calldataOf_inj_of_slots (c : G1Codec G) (hc : Midfall.Assumptions.G1CodecLaws c)
    (hp : p ≤ 2 ^ 256) (ms ms' : List (Msg (Fr p) G)) (inst inst' : Array (Fr p))
    (hshape : ms.map Msg.slot = ms'.map Msg.slot)
    (h : calldataOf c ms (inst.toList.map frWord) = calldataOf c ms' (inst'.toList.map frWord)) :
    ms = ms' ∧ inst = inst' := by
  -- Strategy: pass to byte lists; the head words depend only on the proof size, which the
  -- shape fixes; cancel them, split off the proof region, then the count word, and invert.
  have hsize : (encodeContractProof c ms).size = (encodeContractProof c ms').size := by
    rw [encodeContractProof_size c hc, encodeContractProof_size c hc, hshape]
  rw [calldataOf_eq, calldataOf_eq] at h
  have hl := congrArg bytesToNats h
  rw [bytesToNats_bytesFromNats_of_lt _ (by
        intro n hn
        simp only [List.mem_append, List.mem_flatMap, toU256BeBytes] at hn
        rcases hn with ((((((hn | hn) | hn) | hn) | hn) | hn) | ⟨_, -, hn⟩) <;>
          exact bytesToNats_lt _ n hn),
      bytesToNats_bytesFromNats_of_lt _ (by
        intro n hn
        simp only [List.mem_append, List.mem_flatMap, toU256BeBytes] at hn
        rcases hn with ((((((hn | hn) | hn) | hn) | hn) | hn) | ⟨_, -, hn⟩) <;>
          exact bytesToNats_lt _ n hn)] at hl
  rw [hsize] at hl
  simp only [List.append_assoc, List.append_cancel_left_eq] at hl
  obtain ⟨hP, hrest⟩ := List.append_inj hl (by rw [bytesToNats_length, bytesToNats_length, hsize])
  obtain ⟨-, hI⟩ := List.append_inj hrest (by rw [toU256BeBytes_length, toU256BeBytes_length])
  refine ⟨encodeContractProof_inj c hc hp ms ms' hshape hP, ?_⟩
  have hw := flatMap_toU256_inj _ _ hI
  have hi : inst.toList = inst'.toList :=
    List.map_injective_iff.mpr (fun _ _ hxy => frWord_inj hp hxy) hw
  exact Array.toList_inj.mp hi


omit [Group G] in
/-- **Bounded calldata determines the proof region and the instance words**, whatever the
    message shapes.

    * Statement: if two encodings `calldataOf c ms i` and `calldataOf c ms' i'` are equal and
      shorter than `2^256` bytes, their proof regions are equal byte for byte and their
      instance words are equal.
    * Hypothesis `hb`: the calldata is shorter than `2^256` bytes, so the proof-length word
      (a 256-bit ABI word) determines the proof length. Any real calldata satisfies it. No
      codec law is used.
    * Does not say: that `ms = ms'`; the proof region determines the messages only within one
      slot shape (`encodeContractProof_inj`). -/
theorem calldataOf_inj_of_size (c : G1Codec G) (ms ms' : List (Msg (Fr p) G))
    (i i' : List Word256) (hb : (calldataOf c ms i).size < 2 ^ 256)
    (h : calldataOf c ms i = calldataOf c ms' i') :
    encodeContractProof c ms = encodeContractProof c ms' ∧ i = i' := by
  -- Strategy: as `calldataOf_inj_of_slots`, but the proof length is read from its ABI word
  -- (below `2^256` by `hb`) instead of from the shape.
  have hlt : ∀ (ms : List (Msg (Fr p) G)) (i : List Word256), ∀ n ∈
      (bytesToNats Midfall.Generator.fnSigVerifyProof ++ toU256BeBytes 0x40
        ++ toU256BeBytes (0x40 + 0x20 + (encodeContractProof c ms).size)
        ++ toU256BeBytes (encodeContractProof c ms).size
        ++ bytesToNats (encodeContractProof c ms) ++ toU256BeBytes i.length
        ++ i.flatMap (fun w => toU256BeBytes w.toNat)), n < 256 := by
    intro ms i n hn
    simp only [List.mem_append, List.mem_flatMap, toU256BeBytes] at hn
    rcases hn with ((((((hn | hn) | hn) | hn) | hn) | hn) | ⟨_, -, hn⟩) <;>
      exact bytesToNats_lt _ n hn
  have hsz : ∀ (ms : List (Msg (Fr p) G)) (i : List Word256),
      (encodeContractProof c ms).size ≤ (calldataOf c ms i).size := by
    intro ms i
    rw [calldataOf_eq, bytesFromNats_size]
    simp only [List.length_append, bytesToNats_length]
    omega
  have hQ : (encodeContractProof c ms).size < 2 ^ 256 := lt_of_le_of_lt (hsz ms i) hb
  have hQ' : (encodeContractProof c ms').size < 2 ^ 256 :=
    lt_of_le_of_lt (hsz ms' i') (by rw [← h]; exact hb)
  rw [calldataOf_eq, calldataOf_eq] at h
  have hl := congrArg bytesToNats h
  rw [bytesToNats_bytesFromNats_of_lt _ (hlt ms i),
    bytesToNats_bytesFromNats_of_lt _ (hlt ms' i')] at hl
  simp only [List.append_assoc, List.append_cancel_left_eq] at hl
  obtain ⟨-, hl⟩ := List.append_inj hl (by rw [toU256BeBytes_length, toU256BeBytes_length])
  obtain ⟨hW, hl⟩ := List.append_inj hl (by rw [toU256BeBytes_length, toU256BeBytes_length])
  have hs := toU256BeBytes_inj hQ hQ' hW
  obtain ⟨hP, hl⟩ := List.append_inj hl (by rw [bytesToNats_length, bytesToNats_length, hs])
  obtain ⟨-, hI⟩ := List.append_inj hl (by rw [toU256BeBytes_length, toU256BeBytes_length])
  exact ⟨bytesToNats_inj hP, flatMap_toU256_inj _ _ hI⟩

/-- **A proof region whose leading kinds match a read determines that prefix.** If the kinds of
    `ms₁` are a prefix of the kinds of `ms'`, and `ms₁ ++ ms₂` and `ms'` have the same contract
    bytes, then `ms₁` is a prefix of `ms'`. Used by sanity 4. -/
theorem prefix_of_encodeContractProof (c : G1Codec G) (hc : Midfall.Assumptions.G1CodecLaws c)
    (hp : p ≤ 2 ^ 256) (ms₁ ms₂ ms' : List (Msg (Fr p) G))
    (hshape : ms₁.map Msg.slot <+: ms'.map Msg.slot)
    (h : encodeContractProof c (ms₁ ++ ms₂) = encodeContractProof c ms') : ms₁ <+: ms' := by
  -- Split `ms'` at the length of `ms₁`; its first part has the same slots as `ms₁` (`htake`). The
  -- encodings of `ms₁` and of that first part then have the same size (`encodeContractProof_size`),
  -- so `List.append_inj` separates them, and `encodeContractProof_inj` makes them equal. Hence
  -- `ms₁` followed by the rest of `ms'` is `ms'`.
  obtain ⟨s, hs⟩ := hshape
  have htake : (ms'.take ms₁.length).map Msg.slot = ms₁.map Msg.slot := by
    rw [List.map_take, ← hs]
    simp
  rw [← List.take_append_drop ms₁.length ms', encodeContractProof_append,
    encodeContractProof_append] at h
  have h2 := congrArg bytesToNats h
  rw [bytesToNats_append, bytesToNats_append] at h2
  obtain ⟨h1, -⟩ := List.append_inj h2 (by
    rw [bytesToNats_length, bytesToNats_length, encodeContractProof_size c hc,
      encodeContractProof_size c hc, htake])
  have heq := encodeContractProof_inj c hc hp ms₁ (ms'.take ms₁.length) htake.symm h1
  refine ⟨ms'.drop ms₁.length, ?_⟩
  calc ms₁ ++ ms'.drop ms₁.length = ms'.take ms₁.length ++ ms'.drop ms₁.length := by
        rw [← heq]
    _ = ms' := List.take_append_drop _ _

end Injective

/-! ## 6. A1 and A3 imply that the Rust verifier does not accept the calldata

The verdict `Accepts` exhibits its own native proof `π'` and message list `ms'`; an event
exhibits `π` and `ms`. Both are encoded into the same `cd`, and both have the same count `ni`
of public inputs (the events and `Accepts` take the same `ni`; for two `Carries` of one bounded
`cd` the count is fixed anyway, `carries_count_eq`). The calldata fixes the public inputs and
the proof bytes (`calldataOf_inj_of_size`), but it fixes the messages only once their kinds
(point or scalar, position by position) are known. The hypotheses below say that the kinds of
the messages the verifier reads do not depend on the data. They are stated without any calldata
layout, and proved for the port in `Midfall/Proofs/Algebra/Schedule/` (`Facts.lean`,
`Replay.lean`). -/

section NotAccepts

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **Schedule hypothesis for A3: the kinds of the messages read are fixed.** For the same
    public inputs, any two native proofs that the verifier reads to the end yield message lists
    with the same kind at each position. Proved for the port with the dummy queries off and
    `PointSetsFixed vk F` (`readKindsDetermined_schedule`): the kinds are a function of `F` and
    `vk`, except that at the challenge `x = 0` the opening proof may have fewer point sets, for a
    key that `PointSetsFixed` excludes. -/
def ReadKindsDetermined (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) : Prop :=
  ∀ (inst : Array (Fr p)) (π π' : Bytes) (ms ms' : List (Msg (Fr p) G₁)),
    readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms →
    readMsgs (Gₜ := Gₜ) E H F vk inst π' = some ms' →
    ms.map Msg.slot = ms'.map Msg.slot

/-- **Schedule hypothesis for A1, kinds: the first half reads a prefix of every full read.**
    For the same public inputs, if the first half of the run on `π` succeeds and its logged
    messages decode to `ms₁`, and the verifier reads `π'` to the end as `ms'`, then the kinds
    of `ms₁` are a prefix of the kinds of `ms'`. Proved for the port with the dummy queries off
    (`readKindsPrefix_schedule`). -/
def ReadKindsPrefix (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) : Prop :=
  ∀ (inst : Array (Fr p)) (π π' : Bytes) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript) (ms₁ ms' : List (Msg (Fr p) G₁)),
    runUpToAlgebra E H F vk inst π = .ok ((tr, alg), t₁) →
    t₁.log.toList.mapM (logDispatch E) = some ms₁ →
    readMsgs (Gₜ := Gₜ) E H F vk inst π' = some ms' →
    ms₁.map Msg.slot <+: ms'.map Msg.slot

/-- **Schedule hypothesis for A1, values: the first half depends only on what it read.** For
    the same public inputs, if the first half of the run on `π` succeeds with `(tr, alg)` after
    reading the messages `ms₁`, and the verifier reads `π'` to the end as a list `ms'` that
    starts with `ms₁`, then the first half of the run on `π'` succeeds with the same
    `(tr, alg)`. Proved for the port with the dummy queries off and one law of the point codec
    (`prefixRunDetermined_schedule`): the run looks only at the bytes it consumes. -/
def PrefixRunDetermined (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) : Prop :=
  ∀ (inst : Array (Fr p)) (π π' : Bytes) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript) (ms₁ ms' : List (Msg (Fr p) G₁)),
    runUpToAlgebra E H F vk inst π = .ok ((tr, alg), t₁) →
    t₁.log.toList.mapM (logDispatch E) = some ms₁ →
    readMsgs (Gₜ := Gₜ) E H F vk inst π' = some ms' →
    ms₁ <+: ms' →
    ∃ t₁', runUpToAlgebra E H F vk inst π' = .ok ((tr, alg), t₁')

/-- Equal encodings of bounded calldata have equal public inputs and equal proof bytes. -/
theorem carries_inst_eq (E : VerifierEnv p G₁ G₂ Gₜ) (hp : p ≤ 2 ^ 256) (cd : Bytes)
    (hbound : cd.size < 2 ^ 256) (inst inst' : Array (Fr p)) (ms ms' : List (Msg (Fr p) G₁))
    (hcd : cd = calldataOf E.g1 ms (inst.toList.map frWord))
    (hcd' : cd = calldataOf E.g1 ms' (inst'.toList.map frWord)) :
    encodeContractProof E.g1 ms = encodeContractProof E.g1 ms' ∧ inst = inst' := by
  obtain ⟨hP, hI⟩ := calldataOf_inj_of_size E.g1 ms ms' _ _ (by rw [← hcd]; exact hbound)
    (hcd.symm.trans hcd')
  exact ⟨hP, Array.toList_inj.mp
    (List.map_injective_iff.mpr (fun _ _ hxy => frWord_inj hp hxy) hI)⟩

/-- **Bounded calldata determines the public-input count of a `Carries`.**

    * Statement: if `cd` carries `π` with count `ni` and carries `π'` with count `ni'`, then
      `ni = ni'`.
    * Hypotheses: those of `carries_inst_eq`: `hp`, a scalar fits one word; `hbound`, `cd`
      shorter than `2^256` bytes. No codec law and no schedule hypothesis.
    * Reading: the count is not a free parameter on a given calldata; it is the number of
      instance words `cd` carries, so a calldata carried under one count is carried under no
      other.
    * Proof: `carries_inst_eq` gives `inst = inst'`, and both counts are its size. -/
theorem carries_count_eq (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (hp : p ≤ 2 ^ 256) (cd : Bytes) (hbound : cd.size < 2 ^ 256)
    (ni ni' : Nat) (π π' : Bytes) (inst inst' : Array (Fr p)) (ms ms' : List (Msg (Fr p) G₁))
    (h : Carries (Gₜ := Gₜ) E H F vk ni cd π inst ms)
    (h' : Carries (Gₜ := Gₜ) E H F vk ni' cd π' inst' ms') : ni = ni' := by
  obtain ⟨hn, -, hcd⟩ := h
  obtain ⟨hn', -, hcd'⟩ := h'
  obtain ⟨-, rfl⟩ := carries_inst_eq E hp cd hbound inst inst' ms ms' hcd hcd'
  exact hn.symm.trans hn'

/-- **Sanity 5: A3 implies that the Rust verifier does not accept the calldata.**

    * Statement: if A3 holds on `cd` with count `ni`, `Accepts` with the same `ni` fails on
      `cd`: the accepted proof would carry
      the same public inputs and messages as the event's, and under A3 Rust's equation on that
      proof fails.
    * Hypotheses: `hc`, the codec laws; `hp`, `p ≤ 2^256`; `hbound`, `cd` shorter than `2^256`
      bytes (so the calldata fixes the inputs and the proof bytes); `hsched`,
      `ReadKindsDetermined` (so the proof bytes fix the messages). No calldata layout. -/
theorem not_accepts_of_accPairingCancels (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (ni : Nat) (acc : Option AccumulatorEncoding) (cd : Bytes)
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hp : p ≤ 2 ^ 256)
    (hbound : cd.size < 2 ^ 256) (hsched : ReadKindsDetermined E H F vk)
    (hA3 : AccPairingCancels E H F params vk ni acc cd) :
    ¬ Accepts E H F params vk ni acc cd := by
  -- Assume `Accepts` and unpack both it (`accepts_iff`) and the event. The calldata fixes the
  -- public inputs and the proof bytes (`carries_inst_eq`), and the proof bytes fix the messages
  -- (`encodeContractProof_inj` with `hsched`), so the accepted run is the event's. Without an
  -- accumulator the event is `False`; with one, `pairingCancelsOn_both_fail` says Rust's equation
  -- fails on that run, which contradicts the accepted check (`prepareMsgs_of_verifyMsgs_ok`).
  intro hacc
  obtain ⟨π, inst, ms, ⟨-, hread, hcd⟩, hcancel⟩ := hA3
  obtain ⟨π', inst', ms', -, hread', hok, hcd', -⟩ :=
    (accepts_iff E H F params vk ni acc cd hc.compressedRoundtrip).mp hacc
  obtain ⟨hP, rfl⟩ := carries_inst_eq E hp cd hbound inst inst' ms ms' hcd hcd'
  obtain rfl := encodeContractProof_inj E.g1 hc hp ms ms'
    (hsched inst π π' ms ms' hread hread') (congrArg Midfall.Generator.bytesToNats hP)
  cases acc with
  | none => exact hcancel
  | some enc =>
      obtain ⟨g, a, hg, -, hK, -⟩ := pairingCancelsOn_both_fail E H F params vk enc inst ms hcancel
      obtain ⟨g', hg', hchk⟩ := prepareMsgs_of_verifyMsgs_ok E H F params vk inst ms hok
      rw [hg] at hg'
      cases hg'
      exact hK ((dualMSM_check_iff g params).mp hchk)

/-- **Sanity 4: A1 implies that the Rust verifier does not accept the calldata.**

    * Statement: if A1 holds on `cd` with count `ni`, `Accepts` with the same `ni` fails on
      `cd`: the accepted proof `π'` would
      carry the same public inputs, its messages would start with the event's `ms₁`, so the
      first half of its run would produce the same trace and record, and `linearize` would
      panic on it as on `π`.
    * Hypotheses: `hc`, `hp`, `hbound` as in sanity 5; `hpre`, `ReadKindsPrefix` (so the proof
      bytes fix `ms₁` as a prefix of the accepted messages); `hdet`, `PrefixRunDetermined` (so
      the accepted run's first half equals the event's). No calldata layout. -/
theorem not_accepts_of_lookupZeroDenominator (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (ni : Nat) (acc : Option AccumulatorEncoding) (cd : Bytes)
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hp : p ≤ 2 ^ 256)
    (hbound : cd.size < 2 ^ 256) (hpre : ReadKindsPrefix E H F vk)
    (hdet : PrefixRunDetermined E H F vk)
    (hA1 : LookupZeroDenominator (Gₜ := Gₜ) E H F vk ni cd) :
    ¬ Accepts E H F params vk ni acc cd := by
  -- Assume `Accepts` and unpack it (`accepts_iff_carries`) and the event. The calldata fixes the
  -- public inputs and proof bytes (`carries_inst_eq`); `prefix_of_encodeContractProof` with `hpre`
  -- makes `ms₁` a prefix of the accepted messages, and `hdet` gives the accepted run the same first
  -- half. `verify_of_lookupPanic` then makes Rust's verdict on `π'` an error, contradicting `hv`.
  intro hacc
  obtain ⟨π, inst, ms₁, ms₂, tr, alg, t₁, -, hrun, hlog, hlin, hcd⟩ := hA1
  obtain ⟨π', inst', ms', ⟨-, hread', hcd'⟩, hv, -⟩ :=
    (accepts_iff_carries E H F params vk ni acc cd).mp hacc
  obtain ⟨hP, rfl⟩ := carries_inst_eq E hp cd hbound inst inst' (ms₁ ++ ms₂) ms' hcd hcd'
  have hpref := prefix_of_encodeContractProof E.g1 hc hp ms₁ ms₂ ms'
    (hpre inst π π' tr alg t₁ ms₁ ms' hrun hlog hread') hP
  obtain ⟨t₁', hrun'⟩ := hdet inst π π' tr alg t₁ ms₁ ms' hrun hlog hread' hpref
  rw [verify_of_lookupPanic E H F params vk inst π' tr alg t₁' hrun' hlin] at hv
  cases hv

end NotAccepts

end Midfall.Reference
