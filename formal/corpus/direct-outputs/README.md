# Outputs of the direct quotient mode

The Rust generator can write the quotient check in two ways. The default writes a byte program into the key contract
and an interpreter (the VM) into the verifier. The opt-in mode `QuotientLowering::Direct` writes one Yul function per
gate identity instead, and puts only a table of constants into the key contract. This folder has the outputs of the
second mode. They are references: the Lean generator's direct mode is compared with them byte for byte.

**The mode is not in the pin.** It exists only on a branch of the crate that is not merged, as commit `d5a7e306`.
The outputs here come from the pin `33281c58` with `pin-to-direct.patch`, so they equal neither the pin's outputs nor
those of the branch.

## Files

Each folder has the name of the folder in `../pin-outputs` with the same circuit and configuration. The input files
(`vk.json`, `cs.json`, `generator_config.json`, …) are there and are not copied here.

- `Halo2Verifier.sol`, `Halo2VerifyingKey.sol`: the generator's output, with a separate key, the quotient inside the
  verifier, and no trace or gas checkpoints.
- `direct_program.json`: what the planner decided, for debugging a port. It has the identities as trees, the vectors,
  coefficient runs, product tables, pooled constants, and the memory layout with the order of the steps.
- `pin-to-direct.patch`: the change from the pin to the tree that wrote these files.
- `helper.patch`: the change from `../pin-outputs/helper` to the program that was run.
- `nightfall-exporter.patch`: the change to `../nightfall-key/main.rs` that writes the same three files for Nightfall's
  keys. Those outputs are not stored in the repository. They are in the ignored folder `.toolchain/nightfall-direct`.

## The tree

The patch takes from `d5a7e306` only what the direct mode needs. Where the branch and the pin disagree, the pin wins.

- The branch starts from an older commit, `2023897b`; the pin has 42 commits more.
- The parts of `d5a7e306` that change the trace output of the default mode are left out, and the tests that it changed for
  them are as at the pin. Of its new tests one is left out,
  `direct_trace_reports_corrupted_coefficient_run_by_helper_call`: it reads the logs of a trace render that rejects a
  proof, and at the pin such a render reverts, so it has no logs.
- The commit before it on the branch, `6b3d2096`, changes the VM and the transcript. It is left out entirely.
- **The certificate word is 0.** In direct mode the key's header word 11 (`quotient_manifest_hash`) and the verifier's
  `EXPECTED_QUOTIENT_CERTIFICATE_HASH_WORD` are both 0, and the generator checks it, because there is no VM program to
  certify, the key contract's codehash already pins the constant table, and the word then does not depend on a hash.
  The branch is older than this word and does not have it.
- The function that writes `direct_program.json` is not on the branch. The patch adds it, as the hidden method
  `#[doc(hidden)] SolidityGenerator::direct_quotient_debug_json` and the module `lowering/quotient_direct_debug.rs`.
  It changes no contract.

## To make the files again

Rust 1.90.0 and solc 0.8.30, as for `../pin-outputs`.

1. Check out `33281c58`, run `git apply pin-to-direct.patch`, and copy `../pin-outputs/Cargo.lock.pin-workspace` to
   `Cargo.lock`.
2. Copy `../pin-outputs/helper`, drop the `.txt` endings, run `patch -p1 < helper.patch` in the copy, and replace
   `PIN_TREE` in `Cargo.toml` with the path of the patched tree.
3. Build with `cargo build --release --locked` and rename the binary after its features, as in `../pin-outputs`:

   | binary | options |
   |---|---|
   | `pin-corpus.base` | none |
   | `pin-corpus.ivc` | `--features in-circuit-fewer-point-sets` |
   | `pin-corpus.notrunc` | `--no-default-features` |
   | `pin-corpus.fewer` | `--features outer-fewer-point-sets` |
   | `pin-corpus.singleh` | `--features outer-single-h-commitment` |

4. Run the command given for each circuit below. It writes the default mode to `OUT/vm` and the direct mode to
   `OUT/direct`. If the generator refuses a circuit, `OUT/direct/<name>/refused.txt` has its message.

The other modes of the program: `proofs OUT [SUFFIX]` makes proofs and changed copies of them,
`replay CALLS.json VM_FOLDER DIRECT_FOLDER` runs recorded calls on both verifiers, `sizes FOLDER…` compiles and prints
the sizes.

## What was checked

- **The default mode did not change.** The patched tree, in default mode, wrote all 34 folders of `../pin-outputs` except
  `defects`: their 69 `.sol` files are equal to the recorded ones.
- **The outputs are reproducible.** Every folder was generated twice, in separate processes, with equal bytes.
- **The patch is complete.** Applied to a clean checkout of the pin, it gives the tree that was used.
- **The contracts fit.** All verifiers and keys compile with `--optimize --optimize-runs 200 --via-ir --evm-version cancun
  --no-cbor-metadata` and are below the limit of 24576 bytes of EIP-170. The largest is `ivc-decider`, with
  21931 bytes.
- **The verdicts are the VM's.** 908 calls were run on both verifiers: a valid proof for each circuit, and copies with
  one value changed, or of the wrong form. There was no difference. The calls of the three `public-words` circuits are
  those of `../accumulator-proofs`; 664 more are in `../plain-proofs`. The others are not stored, and a new run makes
  different proofs, because the prover draws a random value from the system.
- **Rust agrees**, with one exception. The native verifier gave the same verdict as the contracts on each generated call,
  except on the valid proof of `ethereum-signature`, where it panics. That is finding A5 of
  `../../docs/contract-improvements.md`. For this circuit only the two contracts are compared.
- **The crate's library tests pass** on the patched tree with the EVM tests on (215 tests). The tests that need fixture
  files were not run.

Not checked: no proof was run on the three `ivc-decider` contracts and on `public-words-12--acc-none`. They were only
compiled, deployed and measured.

**Refused circuits:** none. The direct mode accepts all 27 configurations.

## Sizes and counts

Sizes are bytes of runtime code. `m` is the number of identities. "Calls" is the number of calls run on both verifiers,
with the number of accepted ones in brackets.

| circuit | verifier | key | VM verifier | VM key | m | vectors | runs | tables | constants | calls |
|---|---|---|---|---|---|---|---|---|---|---|
| `bitcoin-signature` | 18942 | 10977 | 17093 | 13921 | 57 | 6 | 7 | 9 | 52 | 84 (1) |
| `ecc-ops` | 12538 | 5441 | 14124 | 5569 | 31 | 0 | 0 | 0 | 10 | 38 (1) |
| `ethereum-signature` | 20964 | 10113 | 23167 | 11841 | 58 | 6 | 7 | 9 | 37 | 97 (1) |
| `hybrid-mt` | 17898 | 7553 | 17991 | 8673 | 42 | 1 | 1 | 0 | 29 | 43 (1) |
| `ivc-decider` | 21931 | 10113 | 20600 | 17057 | 49 | 6 | 6 | 8 | 44 | none |
| `ivc-decider--acc-none` | 20939 | 10113 | 19606 | 17057 | 49 | 6 | 6 | 8 | 44 | none |
| `ivc-decider--acc-point-pair` | 21815 | 10113 | 20485 | 17057 | 49 | 6 | 6 | 8 | 44 | none |
| `membership` | 11631 | 4769 | 12713 | 4609 | 22 | 0 | 0 | 0 | 9 | 35 (1) |
| `native-gadget` | 7500 | 4225 | 8764 | 4257 | 15 | 0 | 0 | 0 | 0 | 31 (1) |
| `poseidon` | 11631 | 4769 | 12713 | 4609 | 22 | 0 | 0 | 0 | 9 | 34 (1) |
| `poseidon--no-truncated-challenges` | 11584 | 4769 | 12666 | 4609 | 22 | 0 | 0 | 0 | 9 | 34 (1) |
| `poseidon--outer-fewer-point-sets` | 11291 | 4769 | 12373 | 4609 | 22 | 0 | 0 | 0 | 9 | 57 (1) |
| `poseidon--outer-single-h-commitment` | 11530 | 4769 | 12612 | 4609 | 22 | 0 | 0 | 0 | 9 | 33 (1) |
| `public-words--acc-point-and-scalar-fixed-tail` | 4300 | 1153 | 4298 | 1153 | 1 | 0 | 0 | 0 | 0 | 47 (7) |
| `public-words-12--acc-none` | 3199 | 1153 | 3197 | 1153 | 1 | 0 | 0 | 0 | 0 | none |
| `public-words-12--acc-point-and-scalar` | 4191 | 1153 | 4189 | 1153 | 1 | 0 | 0 | 0 | 0 | 40 (6) |
| `public-words-8--acc-point-pair` | 4076 | 1153 | 4074 | 1153 | 1 | 0 | 0 | 0 | 0 | 33 (2) |
| `rsa-signature` | 7755 | 4225 | 8940 | 4257 | 15 | 0 | 0 | 0 | 0 | 52 (1) |
| `schnorr-sig` | 12538 | 5441 | 14124 | 5569 | 31 | 0 | 0 | 0 | 10 | 39 (1) |
| `sha-preimage` | 13847 | 7009 | 15107 | 8065 | 35 | 1 | 1 | 0 | 20 | 73 (1) |
| `shape-1-simple-selector-current-row-fixed-scale` | 3333 | 1281 | 3331 | 1281 | 1 | 0 | 0 | 0 | 0 | 15 (1) |
| `shape-2-next-rotation-permutation` | 5972 | 1537 | 6217 | 1569 | 9 | 0 | 0 | 0 | 0 | 20 (1) |
| `shape-3-second-phase-lookup` | 5205 | 1409 | 4988 | 1441 | 5 | 0 | 0 | 0 | 0 | 19 (1) |
| `shape-4-trash-additive-selector-with-lookup` | 5432 | 1409 | 5138 | 1441 | 4 | 0 | 0 | 0 | 0 | 20 (1) |
| `shape-5-complex-selector-second-phase-permutation` | 6099 | 1665 | 6076 | 1697 | 9 | 0 | 0 | 0 | 0 | 21 (1) |
| `shape-6-additive-selector-phase2-permutation` | 6175 | 1537 | 6160 | 1569 | 8 | 0 | 0 | 0 | 0 | 21 (1) |
| `shape-7-full-mixed-lookup-permutation-shape` | 6004 | 1793 | 6252 | 1825 | 9 | 0 | 0 | 0 | 0 | 22 (1) |

## sha256

```
c5f41b2f772546c5450c98ae9c6d9f1f1130018d4ad0d9e44a845ed2b56a2ffe  helper.patch
0b51e7da6b53831ba64d6dff9c397f0013138936ce0322c592366eb46140f004  nightfall-exporter.patch
58ba8e55507771f01d8b75ea45943288ff4fa7e0cb48b769f40d0f32cc86ecab  pin-to-direct.patch
```

### bitcoin-signature

Command `pin-corpus.base both-std OUT`

```
5b535651ab0393f67e6f79ba609d8345daf7e7d75ce3cde813b9c527803afa40  Halo2Verifier.sol
faa4e23536d99a429def8395398645bca1a4d123ddca68c3bf461146e62527d8  Halo2VerifyingKey.sol
1b082c7583a9a89db2e1dcebb002755870410577afa8b8cfcecf2f4391e218ed  direct_program.json
```

### ecc-ops

Command `pin-corpus.base both-std OUT`

```
d1fcb644ecc9018787b0060db1776521873c41cbf59479df9b5766a051107b00  Halo2Verifier.sol
3785c1c948cc9f9e01c896327a80e9fc31b2fd90c65aa314720450ed7f0ea92e  Halo2VerifyingKey.sol
a7a94b23b7a063d34e1efebc27f11c76153b305682df25659f67309821d16d86  direct_program.json
```

### ethereum-signature

Command `pin-corpus.base both-std OUT`

```
0786261c93cf0cc0831d36e718c7d2d5fe694edf18b4f63e340cdf40f6f5579d  Halo2Verifier.sol
1b931b44e898fb99faebee259ce2b6a4b91a30b79b19080d6f4758a30a279eb4  Halo2VerifyingKey.sol
028ef745d896c38ca2efa50bd78bb17333cbc6d315a22ba3424a04eb6f6ff784  direct_program.json
```

### hybrid-mt

Command `pin-corpus.base both-std OUT`

```
548a72880d78312fc1bcfe1e95acbfb106452e0abe5780cead084a161c39a359  Halo2Verifier.sol
69425f3b9911eadc70bbfb9811462e6689d0602b472d3cc10ed2fd4b5acdbc6a  Halo2VerifyingKey.sol
95e8e2ee51d540e6edc88d74194bd517daa220240264949ab0708f73efade0c5  direct_program.json
```

### ivc-decider

Command `pin-corpus.ivc both-ivc OUT`

```
a0bcc0371686f8eceee6e24aa0b10cbea671e102016df9714e928b9c07212a82  Halo2Verifier.sol
c681a26e09ee8fbfe4a17cd94549b0a4ec0953b85aef8ecad8b622f21842043c  Halo2VerifyingKey.sol
8fe9937fd8924c4a0b371f2c0a077aa358976ab63b16347f59636112924625eb  direct_program.json
```

### ivc-decider--acc-none

Command `pin-corpus.ivc both-ivc OUT`

```
c937428bea40909163339cb5c251f97154b4bf942888e4ced4fe21bc58e531a2  Halo2Verifier.sol
adff4b8d538ed2ce020f61133c606a88346d0239f9a25861cbca237b17922030  Halo2VerifyingKey.sol
8fe9937fd8924c4a0b371f2c0a077aa358976ab63b16347f59636112924625eb  direct_program.json
```

### ivc-decider--acc-point-pair

Command `pin-corpus.ivc both-ivc OUT`

```
9c80a813a7f1645a1710e88da58b9c84a609a1bcedbe4d275090187a06cecbe3  Halo2Verifier.sol
6ac9d6bac7f029cabbe16b7329a429b0208cb05f685f4a76d459392051835244  Halo2VerifyingKey.sol
8fe9937fd8924c4a0b371f2c0a077aa358976ab63b16347f59636112924625eb  direct_program.json
```

### membership

Command `pin-corpus.base both-std OUT`

```
799515ce289c16f8f5ba13189426542aa9b8f37c247c6034b7fe1a226ec4769c  Halo2Verifier.sol
8b7a8e4bfaa0899f854f4aa7717b4796101e4b61e45d98e6113d6315aee8c680  Halo2VerifyingKey.sol
949046df9a37238dd048a63cbb978e33c38ad685d19ee87bb64d0d1777df6120  direct_program.json
```

### native-gadget

Command `pin-corpus.base both-std OUT`

```
61de4e23f47fe8cdde5236778173b685164f67780b207417659ccf18c294d648  Halo2Verifier.sol
a36b6abe4635aeb490e2d1e14d6f0fe08f619964046947d0962411a3a3725f7c  Halo2VerifyingKey.sol
67a3c7b61550d90d8823efa2dd2f354922a94831833189226c659442bb833cff  direct_program.json
```

### poseidon

Command `pin-corpus.base both-std OUT`

```
12c18e9ba908e0c229c8960b6b73b015c49756c9e42a9623369f6f99cb7b49f8  Halo2Verifier.sol
c4e16725ac3a7a2db4f5055741ad2948fb41eaa957bf5ec16cab47c6fa92569a  Halo2VerifyingKey.sol
949046df9a37238dd048a63cbb978e33c38ad685d19ee87bb64d0d1777df6120  direct_program.json
```

### poseidon--no-truncated-challenges

Command `pin-corpus.notrunc both-feature OUT --no-truncated-challenges`

```
66cfae47b783193e07ff9aa4815442380ea798b12351031a639dc553b6677815  Halo2Verifier.sol
c4e16725ac3a7a2db4f5055741ad2948fb41eaa957bf5ec16cab47c6fa92569a  Halo2VerifyingKey.sol
949046df9a37238dd048a63cbb978e33c38ad685d19ee87bb64d0d1777df6120  direct_program.json
```

### poseidon--outer-fewer-point-sets

Command `pin-corpus.fewer both-feature OUT --outer-fewer-point-sets`

```
2805159611e0861874ac7bde1dbed61d0ad3099a86819889e0cfebcdbe68dbd6  Halo2Verifier.sol
c4e16725ac3a7a2db4f5055741ad2948fb41eaa957bf5ec16cab47c6fa92569a  Halo2VerifyingKey.sol
441a46999b158c9e0a62d6b52d5f5de8802089bb7cd85c1fe7e0582e0e1d2e44  direct_program.json
```

### poseidon--outer-single-h-commitment

Command `pin-corpus.singleh both-feature OUT --outer-single-h-commitment`

```
05f1c8731225627787f9b4317b094b3e3e8b8a826a2673b88f963f28df1cc6b6  Halo2Verifier.sol
c4e16725ac3a7a2db4f5055741ad2948fb41eaa957bf5ec16cab47c6fa92569a  Halo2VerifyingKey.sol
3bc0756deeeff9276cdf647052556c073e331f1ee18c160a5bcfbb4073646074  direct_program.json
```

### public-words--acc-point-and-scalar-fixed-tail

Command `pin-corpus.base both-shapes OUT`

```
1bbc332f232957aaadba82cfee6e6a84c4939927fb5f2dece3f68b7520e0a3c8  Halo2Verifier.sol
40389bc19045c67f07683db5387c465f79fb1b788bddd385507dbd510da205be  Halo2VerifyingKey.sol
16af5f5b38c293b7ce9b45344fda953330ea561255aa3bb8807896ad36bff5a9  direct_program.json
```

### public-words-12--acc-none

Command `pin-corpus.base both-shapes OUT`

```
1ad9bc62901f2f2cc802061576c715958a7d7f615331f8ad6a78bf8888c1391c  Halo2Verifier.sol
25d657818db176bef759b6069f63fcd892deac1fbb3f66f72e4e49c23f1d0060  Halo2VerifyingKey.sol
16af5f5b38c293b7ce9b45344fda953330ea561255aa3bb8807896ad36bff5a9  direct_program.json
```

### public-words-12--acc-point-and-scalar

Command `pin-corpus.base both-shapes OUT`

```
8a10dc1d00231b9579f8646799062fcff530c0c79fd4e7f624bfa4d449c8e9ba  Halo2Verifier.sol
e6f0a545ec0469e367e19f14e3047546eeb1aba8ffe21268edd4a1201fab2a0b  Halo2VerifyingKey.sol
16af5f5b38c293b7ce9b45344fda953330ea561255aa3bb8807896ad36bff5a9  direct_program.json
```

### public-words-8--acc-point-pair

Command `pin-corpus.base both-shapes OUT`

```
8df67a2cc1cf8f1b471d48812cfad86cae9e431f5e0d755cbe8f86ad9d3d2341  Halo2Verifier.sol
20c266bf6a0a7c77c83fc24d4e3ba3d4e14dacd7aa64d1ca337019c128e2c50b  Halo2VerifyingKey.sol
16af5f5b38c293b7ce9b45344fda953330ea561255aa3bb8807896ad36bff5a9  direct_program.json
```

### rsa-signature

Command `pin-corpus.base both-std OUT`

```
f5a97c250a0885215213b7396f83a68032bfd327bdd8bb2ac40edef30aa658b4  Halo2Verifier.sol
45434a889e1c8500ec422e2dd42161cb109754fa7863d6f57ee120fb77f49e51  Halo2VerifyingKey.sol
67a3c7b61550d90d8823efa2dd2f354922a94831833189226c659442bb833cff  direct_program.json
```

### schnorr-sig

Command `pin-corpus.base both-std OUT`

```
2afa14b6402d51c08f4886a4766d98546ad2aaf1cafdf1563086dd0830b08a8b  Halo2Verifier.sol
bdde8a1af0c7959f55f03b5ef356695fe0c7bc8d0b810f46d0917f4cdd6b2f6c  Halo2VerifyingKey.sol
a7a94b23b7a063d34e1efebc27f11c76153b305682df25659f67309821d16d86  direct_program.json
```

### sha-preimage

Command `pin-corpus.base both-std OUT`

```
e4e8d092d10693bcc9d0db5e9588bd50b0d7aec04fe706f5af01801ec40c5871  Halo2Verifier.sol
1cdc86e5b17b5020cf7db3cac4feb3f6b05c84363c490e7987342fac9c52d0b8  Halo2VerifyingKey.sol
680315f71f7f08ccf720f81dd4aed2e0c9965f73b04531f95db9a01d4412f48b  direct_program.json
```

### shape-1-simple-selector-current-row-fixed-scale

Command `pin-corpus.base both-shapes OUT`

```
d93d522782b06892a5e4bf494fb61545b9a66dd0eafee347b23611b2baf9bbe1  Halo2Verifier.sol
4fb79fc9559888d66919cb80bef594b9caa007a8961799e43e666737d68eaa3a  Halo2VerifyingKey.sol
1dd54d0c588877bc9d98f89865f9d24cf233f8edb94b8556009b7ecae0f9558e  direct_program.json
```

### shape-2-next-rotation-permutation

Command `pin-corpus.base both-shapes OUT`

```
78d02c054bed77f85ef6d99d4f3e108a4eecd751ed0a0f0644e5b84e42d67aef  Halo2Verifier.sol
602cb88d79dfec9d549fa340f52541118d38e99519ca3e900fd6e25367aa84fa  Halo2VerifyingKey.sol
3c4ff340ddb0f8dc41dc1ac2a8ec15164f7f89a0e19cde493165682e99d2dffb  direct_program.json
```

### shape-3-second-phase-lookup

Command `pin-corpus.base both-shapes OUT`

```
92c8592110e68102e20af81a1bfc7808098e518df69381f8d38827f0790bc703  Halo2Verifier.sol
53a1af3a6b8d7c8228d79304042e1bb0b3dedc95e9ce32402b4e13999727b4f6  Halo2VerifyingKey.sol
47b120a26a4c5fd4eb711f0649febfa5f5c4c7b3100cb53254a197e748e411f9  direct_program.json
```

### shape-4-trash-additive-selector-with-lookup

Command `pin-corpus.base both-shapes OUT`

```
bbfb5f17b0143a97cbf693558343be7a0c2d9a2c3a729f83f7895045d5b2ca5a  Halo2Verifier.sol
1a4e9fb360863e13cb77689045a401772bdf96acf9447a4dcd359bb57afccf6b  Halo2VerifyingKey.sol
a7f1023730ac0169ce461b6cd76e331dde796fc2a3a564c50478353b3e2d671f  direct_program.json
```

### shape-5-complex-selector-second-phase-permutation

Command `pin-corpus.base both-shapes OUT`

```
31a66a4e99756f165c1a0c4b5d876f1c38da12f20c65f587544cba40f730cd41  Halo2Verifier.sol
b2634506312577e283b87a19230ce73df6950d3e696a299072af0821ae582b74  Halo2VerifyingKey.sol
6eaff76733d6969f9d7eb6abeea6bcb9a0178e062ac840abb18abc13cc6a1bcd  direct_program.json
```

### shape-6-additive-selector-phase2-permutation

Command `pin-corpus.base both-shapes OUT`

```
5ebec116248d0e9a49ac2acc38d7420fe40e208c6e85057b158745379b2da48d  Halo2Verifier.sol
4ea3caa2ca88cd32e9064e5eee24985df8743c9ee7b44a9724060556883efa44  Halo2VerifyingKey.sol
ddb9b5ad8aaca0e066d3edcb3d574fa590b45bf954c7090a0c2989656d46fa76  direct_program.json
```

### shape-7-full-mixed-lookup-permutation-shape

Command `pin-corpus.base both-shapes OUT`

```
39ea293c4e4169532ea81421035a1f8bf795cd800530c8307efb865dc53ea454  Halo2Verifier.sol
e2bff8f93c59c14cdbba12d9efe8856d02d48cc812485029b32ca03e341a2ce7  Halo2VerifyingKey.sol
fb344512d5a28370f1b0ad08d7acd4e7211199064dac1886db8a640a863d2447  direct_program.json
```
