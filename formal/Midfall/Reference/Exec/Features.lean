/-!
# Midfall.Reference.Exec.Features: the cargo features the Rust verifier branches on

## Purpose
The Rust verifier is compiled differently under several cargo features. The port keeps both
branches of each and selects one by a field of `Features` (port convention R8). Layer:
Reference, the Rust verifier written as Lean functions (docs/SPEC.md §2.3, §3). The verifier
(`Exec/Verifier.lean`), the multi-open (`Exec/Kzg/MultiOpen.lean`), `Exec/Pcs.lean`,
`Exec/Native.lean`, `Exec/VerifyingKey.lean` and `Exec/Accumulator.lean` read it; the
statements build their value with `Features.of` (`Midfall/Spec/Input.lean`).

## Main definitions
* `Features`: four Booleans. `committedInstances`, `truncatedChallenges` and
  `outerSingleHCommitment` are `midnight-proofs` features the verifier tests with `#[cfg]`
  (`proofs/Cargo.toml:74-104`). `outerFewerPointSets` is a `solidity-verifier` feature that
  only the generator reads.
* `Features.solidity`: one fixed value (truncated challenges and committed instances on, the
  other two off), used by the known-answer checks of `Exec/Verifier.lean` and
  `Exec/Kzg/MultiOpen.lean`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
Whether the native verifier adds dummy queries is not a field here: it depends on the
`midnight-proofs` feature `fewer-point-sets` and on a run-time switch, and the port models it
as `VerifierEnv.dummyQueries` (docs/port-audit.md F1; docs/PLAN.md §3, decision 22).

## References
docs/SPEC.md §2.3 ("Build and run conditions"). Rust: `proofs/Cargo.toml:73-119`,
`proofs/solidity-verifier/Cargo.toml:73-90`, `aggregation/Cargo.toml:54-61`.
docs/port-audit.md F1 and F12c. Port conventions R1 to R10: module docstring of
`Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

/-- The cargo features the port branches on (port convention R8).

    Three of them are `midnight-proofs` features that the verifier code tests with `#[cfg]`.
    The fourth, `outerFewerPointSets`, is a `solidity-verifier` feature that only the
    generator reads; the verifier's dummy queries are decided by `VerifierEnv.dummyQueries`
    instead (docs/port-audit.md F1, docs/PLAN.md §3 decision 22). -/
structure Features where
  /-- `midnight-proofs` feature `committed-instances` (`proofs/Cargo.toml:94`, a default
      feature at `:74`; `solidity-verifier` also enables it on its dependency line). -/
  committedInstances : Bool
  /-- `midnight-proofs` feature `truncated-challenges` (`proofs/Cargo.toml:85`), turned on by
      `solidity-verifier`'s feature of the same name (`proofs/solidity-verifier/Cargo.toml:73-76`).
      Read by the verifier (the x1, x3 and x4 truncations in `poly/kzg/mod.rs`). -/
  truncatedChallenges : Bool
  /-- `solidity-verifier` feature `outer-fewer-point-sets`
      (`proofs/solidity-verifier/Cargo.toml:82`), as the generator reads it: it decides
      whether the generated contract plans dummy evaluations
      (`proofs/solidity-verifier/src/lowering/vk.rs:337`). The port's verifier does not read
      it. Whether the native verifier adds dummy queries is midnight-proofs'
      `fewer-point-sets` together with a run-time switch (`proofs/src/poly/kzg/mod.rs:331-334`);
      cargo also turns that feature on through `in-circuit-fewer-point-sets`
      (`proofs/solidity-verifier/Cargo.toml:80`), so it is not this flag. The port models it
      as `VerifierEnv.dummyQueries` (docs/port-audit.md F1). -/
  outerFewerPointSets : Bool
  /-- `midnight-proofs` feature `single-h-commitment` (`proofs/Cargo.toml:104`), read by the
      verifier at `proofs/src/plonk/verifier.rs:287-291`. `solidity-verifier` turns it on with
      `outer-single-h-commitment` (`proofs/solidity-verifier/Cargo.toml:87`); cargo would also
      turn it on through the single-h features of `aggregation`, `circuits` and `zk_stdlib`
      (docs/port-audit.md F1), none of which v1 enables. -/
  outerSingleHCommitment : Bool

/-- One fixed feature set: truncated challenges on, committed instances on, the generator's
    `outer-fewer-point-sets` and `outer-single-h-commitment` off. Only known-answer checks use
    it; the statements use `Features.of` (`Midfall/Spec/Input.lean`), not this value.

    The recorded IVC and Moonlight decider runs use
    `evm,truncated-challenges,in-circuit-fewer-point-sets`
    (`proofs/solidity-verifier/docs/reference/REPRODUCIBLE_BUILDS.md`), and the Nightfall build
    enables `truncated-challenges` and `keccak-transcript` only (docs/SPEC.md §2.3). In the
    first profile `in-circuit-fewer-point-sets` compiles midnight-proofs' dummy-query pass into
    the outer verifier (`proofs/solidity-verifier/Cargo.toml:80`, `aggregation/Cargo.toml:55-56`);
    whether that pass runs is `VerifierEnv.dummyQueries`, not a field here
    (docs/port-audit.md F1). -/
def Features.solidity : Features where
  committedInstances := true
  truncatedChallenges := true
  outerFewerPointSets := false
  outerSingleHCommitment := false

end Midfall.Halo2
