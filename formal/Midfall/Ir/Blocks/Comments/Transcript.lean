import Midfall.Ir.Blocks.Comments.Helpers

/-!
# Midfall.Ir.Blocks.Comments.Transcript: the comments printed in the transcript segment

## Purpose
The comment lines that the builders of `Midfall.Ir.Blocks.Transcript` (`Absorb`, `Reads`,
`Segment`) print, kept as data so that the builders read as code. Each definition is the list of
lines printed before one statement; its docstring says which and where it is in the deployed
contract. A comment that names a number (a phase, a lookup, a challenge) is a function of it. They
are `abbrev`s, so that `simp` sees through them in the proofs about the printed text, as it did
when the lines were written in the builders. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `banner`, `digest`, `identity`, `identityZero`, `instanceCount`, `instanceCanonical`,
  `instanceAbsorb`, `reads`, `adviceWalk`, `close`, `closeSuccess`: the builders of `Absorb`.
* `phase`, `adviceStore`, `evalSpill`, `evalAbsorb`, `x3Mask`: the builders of `Reads`.
* `userChallenge`, `lookupHelpers`, `lookupAcc`: the comments of `Segment` with a number.
* `theta`, `multiplicities`, `betaGamma`, `permZ`, `lookups`, `trash`, `trashcans`, `y`,
  `quotient`, `x`, `evaluations`, `evalCanonical`, `x1x2`, `fCom`, `x3`, `qEvals`,
  `qEvalCanonical`, `x4`, `pi`: the section comments of `Segment`, in the order of the segment.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/TranscriptProofParser.yul`. The line
numbers are those of the deployed `Halo2VerifierFee12345B8.sol` (deployed lines 899–1232).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Transcript

/-! ### `Absorb`: the head, the identity, the instances -/

/-- The banner before `let buf_len := transcript_init()`; its first line is shifted by the include
    tag's four spaces (deployed lines 899–916). -/
abbrev banner : List Trivia :=
  [.shifted 4 bar, c' "Transcript: VK digest + instances + proof.", c' "",
   c' "This block is the Solidity mirror of the native Midfall verifier",
   c' "transcript schedule. It does three jobs at once:", c' "",
   c' "  1. Absorb public data and proof bytes into the streaming",
   c' "     Keccak transcript in exactly the native order.",
   c' "  2. Decode/range-check proof scalars and canonical G1 calldata.",
   c' "  3. Copy proof commitments/evaluations into planned memory",
   c' "     slots consumed by Lagrange, quotient, PCS, and pairing",
   c' "     blocks later in the verifier.", c' "",
   c' "`buf_len` is a write cursor into the transcript buffer. The",
   c' "helper functions append bytes and return the new cursor; squeeze",
   c' "helpers hash memory[TRANSCRIPT_MPTR..buf_len), reseed the buffer",
   c' "with the digest, and write the sampled Fr challenge to memory.", c' bar]

/-- Before the absorb of the key's digest (deployed lines 918–923). -/
abbrev digest : List Trivia :=
  [c' "VK_DIGEST_MPTR holds the digest as a BE 32-byte word (the",
   c' "VK contract stores it via `mstore`, which matches the",
   c' "Keccak Fq transcript input).", c' "",
   c' "This digest commits to the verifier key / constraint system",
   c' "before any proof material is read."]

/-- Before the block that absorbs the identity of the committed instance (deployed lines
    926–933). -/
abbrev identity : List Trivia :=
  [c' "Absorb committed_pi = G1Affine::identity() when the",
   c' "`committed-instances` feature is on in midnight-proofs.",
   c' "Under the patched `Hashable<Keccak256>::to_input` (see",
   c' "`midfall/proofs/src/transcript/implementors.rs`), the",
   c' "identity hashes as 128 zero bytes (EIP-2537 (0,0)",
   c' "convention), NOT the 48-byte ZCash compressed form",
   c' "0xc0||47*0x00 that the previous emitter produced.",
   c' "Native verifier absorbs this BEFORE the instance count."]

/-- Before the first of the four zero words, inside that block (deployed lines 935–938). -/
abbrev identityZero : List Trivia :=
  [c' "128 zero bytes: zero out 4 consecutive 32-byte words", c' "at buf_len.",
   c' "This is a raw transcript absorb, not a memory slot kept for",
   c' "later elliptic-curve operations."]

/-- Before the absorb of the number of public inputs (deployed lines 947–950). -/
abbrev instanceCount : List Trivia :=
  [c' "Native verifier absorbs a length scalar before instance",
   c' "values; Keccak Fq transcript input is canonical BE.",
   c' "The ABI length was already checked against this generated",
   c' "constant in VkLoading.yul."]

/-- Before the range check of a public input, in the loop (deployed lines 958–960). -/
abbrev instanceCanonical : List Trivia :=
  [c' "Public inputs are BLS12-381 scalar-field elements. They",
   c' "must be canonical before transcript absorption; accepting",
   c' "non-canonical encodings would admit transcript aliases."]

/-- Before the absorb of a public input, in the loop (deployed lines 962–963). -/
abbrev instanceAbsorb : List Trivia :=
  [c' "Instances are passed BE in calldata, matching the",
   c' "Keccak Fq transcript input."]

/-! ### `Absorb`: the proof reads and the closing checks -/

/-- Before `let proof_cptr`: the banner of the proof reads (deployed lines 969–987). -/
abbrev reads : List Trivia :=
  [c' bar, c' "Per-user-phase reads + challenge squeezes.", c' "",
   c' "Each proof G1 is already EIP-2537 padded in calldata. The",
   c' "verifier validates and absorbs that 128-byte form, then copies",
   c' "it into the corresponding per-category MPTR. The PCS /",
   c' "quotient-fold blocks below dereference those MPTRs.", c' "",
   c' "All G1 reads follow the same pattern:",
   c' "  - common_uncompressed_g1 canonicalizes/range-checks the two Fp",
   c' "    coordinates and appends the exact 128 calldata bytes;",
   c' "  - calldatacopy stores the same 4-word G1 slot in planned",
   c' "    memory for later EIP-2537 precompile calls;",
   c' "  - proof_cptr advances by one G1 byte length.", c' bar,
   c' "proof_cptr walks the raw proof bytes inside the ABI `bytes`",
   c' "payload. Every successful read advances it exactly once, and the",
   c' "final equality check below proves the parser consumed the whole",
   c' "generated proof layout."]

/-- Before `let advice_walk` (deployed lines 989–990). -/
abbrev adviceWalk : List Trivia :=
  [c' "advice_walk mirrors proof commitment order into the contiguous",
   c' "G1 commitment memory region used by PCS and quotient folding."]

/-- Before the test that the proof was read to its end (deployed lines 1220–1227). -/
abbrev close : List Trivia :=
  [c' "The hand-rolled proof parser must consume exactly the ABI",
   c' "`proof` bytes before the `instances` length word. This is",
   c' "redundant with the generated proof length today, but makes",
   c' "future proof-layout drift fail closed.", c' "",
   c' "NUM_INSTANCE_CPTR is the calldata word immediately after the",
   c' "dynamic proof bytes payload. If proof_cptr lands anywhere else,",
   c' "some section was under-read or over-read."]

/-- Before the last test of `success` (deployed lines 1229–1231). -/
abbrev closeSuccess : List Trivia :=
  [.blank, c' "`success` carries deferred canonicality failures from public",
   c' "instance reads. G1/proof scalar helpers revert immediately."]

/-! ### `Reads` -/

/-- Before the advice loop of user phase `phase`, 1-based (deployed lines 992–995, phase 1). -/
abbrev phase (phase : Nat) : List Trivia :=
  [c' s!"---- User phase {phase} ----",
   c' "Advice commitments for this phase are absorbed before the phase's",
   c' "challenge squeezes. The number of commitments and challenges is",
   c' "generated from the protocol plan."]

/-- Before the `calldatacopy` of an advice commitment, in the loop (deployed line 1000). -/
abbrev adviceStore : List Trivia :=
  [c' "Store the commitment at its phase-ordered advice slot."]

/-- Before the spill of an evaluation, in the evaluation loop (deployed line 1150). -/
abbrev evalSpill : List Trivia :=
  [c' "Spill for quotient numerator and PCS codegen."]

/-- Before the absorb of an evaluation, in the evaluation loop (deployed lines 1153–1154). -/
abbrev evalAbsorb : List Trivia :=
  [c' "Absorb the exact BE field word used by the native",
   c' "Keccak transcript."]

/-- Before the mask of `x3`, printed with `truncated_challenges` (deployed lines 1177–1185). -/
abbrev x3Mask : List Trivia :=
  [c' "truncated-challenges mirrors midnight-proofs",
   c' "proofs/src/poly/kzg/mod.rs:",
   c' "  - x3 is the f_com evaluation point and is truncated",
   c' "    immediately after squeeze.",
   c' "  - x1 and x4 remain full squeezed Fr words, but later PCS",
   c' "    batching stores truncate(x1^i) and truncate(x4^i) while",
   c' "    keeping the internal power accumulators full precision.",
   c' "This direct x3 mask is therefore one part of the PCS truncation",
   c' "rule, not the only truncated value used by the verifier."]

/-! ### `Segment`: the comments with a number -/

/-- Before the squeeze of user-phase challenge `j`; "for phase" prints `j + 1`, as the generator
    does (`Midfall.Ir.userSqPC`). The deployed contract has no user-phase challenge. -/
abbrev userChallenge (j : Nat) : List Trivia :=
  [c' s!"User-phase challenge {j} for phase {j + 1}. The",
   c' "challenge slots are contiguous under CHALLENGE_MPTR, but each",
   c' "phase owns a generated offset."]

/-- Before the helper loop of lookup `i`, which has `n` helpers (deployed lines 1051–1052, lookup
    0). -/
abbrev lookupHelpers (i n : Nat) : List Trivia :=
  [c' s!"lookup {i}: {n} helper(s) + 1 acc", c' s!"Helper commitments for lookup {i}."]

/-- Before the read of the accumulator of lookup `i` (deployed lines 1061–1062, lookup 0). -/
abbrev lookupAcc (i : Nat) : List Trivia :=
  [c' s!"Accumulator commitment for lookup {i}. This is",
   c' "always one G1 when the lookup section is present."]

/-! ### `Segment`: the sections -/

/-- Before the squeeze of `theta` (deployed lines 1005–1010). -/
abbrev theta : List Trivia :=
  [.blank, c' "---- theta ----",
   c' "From this point onward the transcript alternates between",
   c' "squeezed challenges and proof commitments exactly as",
   c' "midnight-proofs does in `plonk/verifier.rs`.",
   c' "theta batches lookup input expressions."]

/-- Before `let lookup_m_walk`, when there are lookups (deployed lines 1012–1014). -/
abbrev multiplicities : List Trivia :=
  [c' "---- multiplicities (one G1 per lookup) ----",
   c' "Lookup multiplicity commitments are absorbed after theta and",
   c' "copied into their own contiguous G1 region."]

/-- Before the squeeze of `beta` (deployed lines 1024–1028). -/
abbrev betaGamma : List Trivia :=
  [.blank, c' "---- beta, gamma ----",
   c' "beta and gamma are the permutation/lookup randomizers. They are",
   c' "squeezed after lookup multiplicities and before permutation",
   c' "product commitments, matching the native verifier schedule."]

/-- Before `let perm_z_walk`, when there are permutation products (deployed lines 1031–1033). -/
abbrev permZ : List Trivia :=
  [c' "---- permutation Z products ----",
   c' "Permutation product commitments are used by the permutation",
   c' "identities in the quotient numerator and later by PCS openings."]

/-- Before `let lookup_helper_walk`, when there are lookups (deployed lines 1043–1048). -/
abbrev lookups : List Trivia :=
  [c' "---- lookup helpers + accumulators (per-lookup) ----",
   c' "Each lookup contributes zero or more helper commitments followed",
   c' "by its lookup accumulator Z commitment. The generated layout keeps",
   c' "helper commitments and accumulator commitments in separate memory",
   c' "regions because the quotient/PCS schedules address them",
   c' "differently."]

/-- Before the squeeze of `trash_challenge` (deployed lines 1083–1088). -/
abbrev trash : List Trivia :=
  [.blank, c' "---- trash_challenge ----",
   c' "Midnight squeezes this challenge unconditionally, even when the",
   c' "circuit has no trash arguments.",
   c' "Keeping this squeeze unconditional preserves transcript",
   c' "compatibility across circuits with and without trash columns."]

/-- Before `let trashcan_walk`, when there are trashcans (deployed lines 1090–1092). -/
abbrev trashcans : List Trivia :=
  [c' "---- trashcans ----",
   c' "Trashcan commitments are optional, but when present they are",
   c' "absorbed before y so the quotient batching challenge binds them."]

/-- Before the squeeze of `y` (deployed lines 1102–1105). -/
abbrev y : List Trivia :=
  [.blank, c' "---- y ----",
   c' "y batches all quotient identities. Quotient commitments are read",
   c' "only after y is sampled, matching the Rust verifier flow."]

/-- Before `let quotient_walk` (deployed lines 1107–1115). -/
abbrev quotient : List Trivia :=
  [.blank, c' "---- quotient commitment(s) ----",
   c' "Each uncompressed quotient commitment is calldatacopied directly to",
   c' "QUOTIENT_LIMB_COMMS_MPTR_BASE; the Horner fold below reads",
   c' "them back from memory. common_uncompressed_g1 absorbs the",
   c' "128-byte calldata form into the transcript verbatim.", c' "",
   c' "Multi-limb quotient mode reads several Q_i commitments; single-H",
   c' "mode renders this loop with one limb."]

/-- Before the squeeze of `x` (deployed lines 1125–1128). -/
abbrev x : List Trivia :=
  [.blank, c' "---- x ----",
   c' "x is the main evaluation point. Values read after this point are",
   c' "alleged polynomial evaluations at x or derived PCS openings."]

/-- Before the block of the evaluations (deployed lines 1130–1139). -/
abbrev evaluations : List Trivia :=
  [.blank, c' "---- evaluations ----",
   c' "Optimisation H3: the off-chain Solidity proof shim rewrites",
   c' "proof scalars into BE calldata words. Spill each decoded eval",
   c' "into REVERSED_EVALS_MPTR in the same iteration we range-check",
   c' "it, so downstream references can use cheap mload.", c' "",
   c' "The Rust verifier conceptually reads evaluations in query order.",
   c' "The lowering plan arranges REVERSED_EVALS_MPTR in the order used",
   c' "by the quotient VM/direct evaluator, hence the generated name."]

/-- Before the range check of an evaluation, in its loop (deployed lines 1146–1148). -/
abbrev evalCanonical : List Trivia :=
  [c' "Proof evaluation scalars must be canonical Fr elements",
   c' "before they are absorbed or made available to quotient",
   c' "reconstruction."]

/-- Before the squeeze of `x1` (deployed lines 1159–1162). -/
abbrev x1x2 : List Trivia :=
  [.blank, c' "---- x1, x2 ----",
   c' "x1 and x2 batch the KZG multi-opening reduction. They are",
   c' "squeezed after all polynomial evaluations are absorbed."]

/-- Before the read of `f_com` (deployed lines 1165–1169). -/
abbrev fCom : List Trivia :=
  [.blank, c' "---- f_com (1 uncompressed G1) ----",
   c' "f_com is the commitment to the batched polynomial used by the PCS",
   c' "multi-open protocol. It is both transcript material and later",
   c' "pairing/MSM input."]

/-- Before the squeeze of `x3` (deployed lines 1173–1175). -/
abbrev x3 : List Trivia :=
  [.blank, c' "---- x3 ----", c' "x3 is the PCS evaluation point for f_com."]

/-- Before the store of `Q_EVAL_CPTR_MPTR` (deployed lines 1187–1195). -/
abbrev qEvals : List Trivia :=
  [.blank, c' "---- q_evals (one Fq per point set) ----",
   c' "q_evals are not spilled into REVERSED_EVALS_MPTR because the PCS",
   c' "emitter reads them as a contiguous calldata range from the saved",
   c' "Q_EVAL_CPTR_MPTR cursor.", c' "",
   c' "Each q_eval is the claimed evaluation for one prepared point set",
   c' "in the KZG multi-open reduction. They are still transcript",
   c' "material and must be range-checked as Fr scalars."]

/-- Before the range check of a `q_eval`, in its loop (deployed line 1201). -/
abbrev qEvalCanonical : List Trivia :=
  [c' "Canonical Fr check before transcript absorption."]

/-- Before the squeeze of `x4` (deployed lines 1206–1209). -/
abbrev x4 : List Trivia :=
  [.blank, c' "---- x4 ----",
   c' "x4 is the final PCS batching challenge, sampled after q_evals",
   c' "and before the opening proof point pi."]

/-- Before the read of `pi` (deployed lines 1211–1215). -/
abbrev pi : List Trivia :=
  [.blank, c' "---- pi (1 uncompressed G1) ----",
   c' "pi is the KZG opening proof commitment. It is the last proof",
   c' "object absorbed into the transcript and later becomes one side of",
   c' "the final pairing check."]

end Midfall.Ir.Comments.Transcript
