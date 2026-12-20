# Midfall IVC Solidity comparison

The original Lean generator reproduced all three Rust files byte for byte. The checked Lean compiler produced **10 changed blocks** across the verifier and the quotient evaluator. The verifying key is unchanged. The two complete bundles deploy with their respective evaluators. Their public `BUILD_ID()` values differ, and equivalence of `verifyProof` for every input remains unproved.

The comparison uses the [tracked Rust export](../../proofs/solidity-verifier/target/ivc-keccak-solidity-dump/) and [IVC conformance inputs](../fixtures/conformance/ivc/build.json) at `e4a2f045556218f24848a935c125a9a2f1d714df`, together with the checked compiler in the local working tree. The configuration has a k = 20 decider, k = 19 IVC, 16 instances, an accumulator at offset 4 and an external quotient evaluator. The compiler sources were local changes at comparison time. The commit alone does not capture them.

## Every source difference

[The line-by-line table](ivc-solidity-diff.csv) records the exact source text, including indentation and blank lines. Its 193 rows reconstruct the checked bundle from the Rust files and also reconstruct the originals in reverse. Line numbers are one-based. A blank number means there is no corresponding line. A numbered empty cell represents an empty line. Each listed line ends in LF. Insertion points refer to the unmodified Rust file.

| ID | Rust lines | Checked lines | Area | Difference |
| --- | ---: | ---: | --- | --- |
| V1 | 101–102 | 101–102 | Evaluator pin | Change the expected length from 9,656 to 15,670 bytes and replace the runtime code hash. Both the constructor and proof path check these constants. |
| V2 | 287 | 287 | Build metadata | Change the public `BUILD_ID` because the public compiler uses a different feature string. The control build with the full Cargo feature string restores the original ID. |
| V3 | After 1269 | 1270–1296 | Proof points | Check the 7,876-byte minimum at this stage and validate 34 raw G1 encodings with precompile `0x0c` and scalar zero. The first 32 start at byte 100 with stride 128. The last two start at 7,460 and 7,748. Failure reverts with empty data. |
| V4 | 1703–1705 | 1730 | Comment | Shorten the explanation of the Lagrange helper status. |
| V5 | 1732 | 1757 | Lagrange weights | Run `batch_invert` only if `x_n_minus_1` is nonzero. At a domain point, skip inversion and follow Lean’s zero-weight convention. |
| V6 | 1784–1786 | 1809 | Comment | Update the explanation of the domain-point case in the failure block. |
| V7 | After 1789 | 1813–1820 | Lookup denominators | Insert five zero-denominator checks before quotient evaluation. Each failed check reverts with empty data. |
| E1 | 108 | 108 | Comment | Refer to `QUOTIENT_OUTPUT_MPTR` instead of saying `0x80`. Both versions already set the constant to `0x1000`. |
| E2 | After 113 | 114 | Memory guard | Revert when the entry free-memory pointer exceeds `QUOTIENT_OUTPUT_MPTR`. |
| E3 | After 119 | 121–266 | Quotient program | Check 144 consecutive words against generated constants before dispatch, from `0x50a0` through `0x6280` inclusive. The block includes one blank line and a comment. |

V denotes [Halo2Verifier.sol](../fixtures/conformance/ivc/Halo2Verifier.sol) and E denotes [Halo2QuotientEvaluator.sol](../fixtures/conformance/ivc/Halo2QuotientEvaluator.sol). All 696 lines of [Halo2VerifyingKey.sol](../fixtures/conformance/ivc/Halo2VerifyingKey.sol) match. The changes comprise five executable blocks, two constant blocks and three comment-only blocks. V5 changes intermediate behavior. Establishing agreement on final acceptance would require a separate argument.

## Artifact sizes in bytes

| Contract | Rust source | Checked source | Lines removed / added | Rust creation | Checked creation | Rust runtime | Checked runtime |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Verifier | 150,888 | 157,148 | 10 / 41 | 13,914 | 14,829 | 11,899 | 12,814 |
| Quotient evaluator | 97,477 | 115,788 | 1 / 148 | 9,682 | 15,696 | 9,656 | 15,670 |
| Verifying key | 78,333 | 78,333 | 0 / 0 | 16,363 | 16,363 | 17,025 | 17,025 |

Each side used solc 0.8.30+commit.73712a01, via IR, optimizer enabled with one run, Cancun target and CBOR disabled. The key runtime is the code its constructor returns. Separate local Prague EVMs deployed the key, evaluator and verifier in that order at the same respective addresses. The Rust export and original Lean port had identical creation images and installed code.

| Value | Rust export and original Lean port | Checked Lean public build |
| --- | --- | --- |
| Evaluator runtime Keccak-256 | `0x4a179319f2a68f9ed2082c60ac77bdb5adcfda918a7c3917f4ecb23264cee575` | `0x27bced9e7ea173ff9f9dd0b7c5d1cd8c8ad189d40d6a91f06bf140961e1fc7ad` |
| Public BUILD_ID() | `0xdf34637b67683c186c3f4ebcd3dd88f5a9bc5b57a598f7d1a69ef0eb1fd20023` | `0x7d9f6fe0809bf96f5498d0fd825a6e44fd6def739f6e9da6abfff50b976d8a72` |
| Installed verifier Keccak-256 at the local addresses | `0x376b9329b7ccf81353776c709b368ab4df71e8f18754d8b125277ad6cd4cba0d` | `0x3954b705706bdb79d0f0bce58d9cfd8bdcbe1b805d304e55f399c5e2ff6300f7` |
| Verifier source SHA-256 | `c9347fde1dfeed43fd1dcc53cf9b6d165b02123e25497cf47001c7b3a6bd93b9` | `34827959e9b2102cf94c783f67294dd527e35c702ae3fb3ac774b7e72764c51f` |
| Evaluator source SHA-256 | `4086ef353eb00d62c9b803ff494d6f272ef32e2d1244fe4eed042b924b83d52e` | `fc9abd2f8788b29c5525d864a1c0b419c821476fb36053b40d6acfc2b95d3096` |
| Key source SHA-256 | `f758587480759d1fc694da6e4d1d6d52352a8d3e530e053feed73c078e2934a2` | Identical |

**Deployment.** Each verifier rejected the other evaluator with `invalid quotient`. Keeping the historical pin while compiling the checked evaluator also failed construction. Compiling that evaluator first and feeding its actual length and hash to Lean changed only V1 compared with the checked build using the old pin. The second pass reproduced the entire evaluator byte for byte.

**Build ID.** The [public compiler](../Midfall/Compiler/Ceremony/Input.lean#L98) uses `truncated-challenges`. At a fixed pin, switching to the [full Cargo tag](../Midfall/Compiler/Decider/Profile.lean#L31) changed only V2. The getter alone cannot establish file identity.

## Separate public test setup

The [historical exporter](../../proofs/solidity-verifier/tests/ivc_keccak_solidity.rs#L2383) produces no proof. No matching calldata was available for that key (transcript prefix `39e6dda9`). For the following two tests, both Lean generators were rerun with the same **public test key** (prefix `6fef609b`) and their respective evaluator pins. Each used the same 8,420-byte calldata for each case. The reference column comes from the native Rust test fixture.

| Test input | Native batched check | Original Lean port in EVM | Checked build in EVM | Gas difference |
| --- | --- | --- | --- | ---: |
| Valid proof and carried opening | Accept | Returned true, 1,284,473 gas | Returned true, 1,705,174 gas | +420,701 |
| Valid outer opening and invalid carried opening | Reject | Reverted `ProofRejected()`, 1,284,375 gas | Reverted `ProofRejected()`, 1,705,076 gas | +420,701 |

Gas includes the entire test transaction. These measurements apply only to the two test vectors on this local EVM. They do not measure historical-key proof execution.

## What the proof covers

* The exact identity theorem for the original Lean port compares the materialized files. The [checked compiler](../Midfall/Compiler/Decider/Variant.lean#L62) adds [verifier checks](../Midfall/Compiler/Stamp.lean#L38), the [Lagrange change](../Midfall/Compiler/Weights/Source.lean#L25), [lookup checks](../Midfall/Compiler/DirectFamilies/Guard.lean#L40) and [evaluator checks](../Midfall/Compiler/Evaluator/Generate.lean#L104). Its exact-file theorem cannot transfer through the original renderer’s byte match.
* The production k = 20 SRS matched the processed SHA-256 digest in [params.json](../fixtures/conformance/ivc/params.json). Rust recomputed both aggregates over all 1,048,576 basis points and checked the pairing. Lean reproduced the same 768-byte pairing frame and ran the checked source generator using those aggregates. A conditional Lean lemma connects that computation to [public generation](../Midfall/Compiler/Compact/DeciderPublic.lean#L51) given matching sums, basis length and a positive pairing result. Those concrete setup facts were checked natively. A complete Lean kernel certificate for this setup remains open.
* [Decider.check_files](../Midfall/Compiler/Decider/Certificate.lean#L110) connects accepted source to [Decider.verify](../Midfall/Compiler/Decider/Native.lean#L50), including the carried accumulator, subject to the backend, gas, call value and installation hypotheses. [Decider.agreement](../Midfall/Compiler/Decider/Execution.lean#L97) needs two successful checked generations. Only one renderer here follows that path. The historical verifier still needs a proof of acceptance equivalence or its own correctness proof.
* The [site model](../Midfall/Compiler/Decider/Site.lean#L39) uses the evaluator image for hash and size. The execution theorem interprets source. Closing the deployed-code claim also requires connecting the Solidity compiler output and the installed runtimes to those semantics.
