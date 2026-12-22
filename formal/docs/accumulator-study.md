# Accumulator study: encoding and checking a public KZG accumulator

Read-only investigation, 2026-12-21. Sources are the worktree at commit `33281c58` (main)
unless marked. Paths without a prefix are relative to the worktree root
`/Users/juliencoolen/midfall/.claude/worktrees/lean4-solidity-formal-verify-5151dc`.
`SV/` abbreviates `proofs/solidity-verifier/`, `T/` abbreviates
`SV/templates/partials/verifier/`. `ML/` is `~/Moonlight` (commit `a7fc1be`). `NF/` is
`~/nightfall_4_PV/blockchain_assets/contracts/proof_verification/generated/fee_12345/`.

**What was decided from this study** is in SPEC.md §2.3, and the Lean definition is
`formal/Midfall/Reference/AccumulatorVerdict.lean`. On one point the decision differs from the
"Proposed statement" at the end of this file: with the identity flag set, the coordinate words
are not required to be the canonical ones.

**Version warning, read first.** The Lean port (`formal/Midfall/Reference/Exec/Accumulator.lean`)
was copied from the earlier project, branch `formal/baseline`, commit `7730c420`
(`formal/docs/reference-port-inventory.md:8-10`). The templates at that commit differ from this
worktree in three ways that change the specification (checked with `git show 7730c420:...`):

| | `7730c420` (what Lean ports) | this worktree, `33281c58` (and the Nightfall contracts) |
|---|---|---|
| point-pair layout | each point has an identity-flag word (10 words); `point_words` always adds the flag (`api.rs:110-112` at 7730c420) | no flag words (8 words), identity rejected (`SV/src/api.rs:120-129`, `:141-145`; `T/AccumulatorHelpers.yul:129-160`) |
| batching hash preimage | `tag ‖ vk_digest ‖ kzg_rhs ‖ kzg_lhs ‖ acc_rhs ‖ acc_lhs`, 0x240 bytes (`FinalPairing.yul:18-22`, `layout/mod.rs:338,348,911` at 7730c420) | `tag ‖ kzg_rhs ‖ kzg_lhs ‖ acc_rhs ‖ acc_lhs`, 0x220 bytes, no vk_digest (`T/FinalPairing.yul:18-27`; `SV/src/lowering/layout/mod.rs:145-160`, `:719`) |
| carried/tail scalar `< r` | checked inside `validate_public_accumulator` (`AccumulatorHelpers.yul:226,290,321` at 7730c420) | not checked there; every instance word is checked `< r` by the transcript absorber (`T/TranscriptProofParser.yul:55-68`) |

Which commit is the target of the formal work is open question Q1 at the end.

---

## 1. The object

### 1.1 Types

- `Msm<S>` (`circuits/src/verifier/msm.rs:49-54`): `bases: Vec<S::C>`, `scalars: Vec<S::F>`,
  `fixed_base_scalars: BTreeMap<String, S::F>`. It denotes
  `⟨scalars, bases⟩ + ⟨fixed_bases, fixed_base_scalars⟩` (`msm.rs:40-48`); the fixed bases are not
  stored but supplied by name at evaluation time.
- `Accumulator<S>` (`circuits/src/verifier/accumulator.rs:69-73`): `lhs: Msm<S>`, `rhs: Msm<S>`.
- For the BLS12-381 instantiation `BlstrsEmulation` (`circuits/src/verifier/types.rs:129-137`):
  `S::C` is BLS12-381 G1 (projective), `S::F` is the scalar field Fr (called `Fq` in
  midnight_curves), the point gadget is `AssignedForeignPoint<F, C, C>` (`types.rs:132`).

### 1.2 Fixed bases

`fixed_bases(vk_name, vk)` (`circuits/src/verifier/mod.rs:113-133`) builds the map

| name | base |
|---|---|
| `"-G"` | `-G` where `G = S::C::generator()` (`mod.rs:119`) |
| `"{vk_name}_fixed_com_{i}"`, `i < vk.fixed_commitments().len()` | `vk.fixed_commitments()[i]` (`mod.rs:90-92`, `:124-126`) |
| `"{vk_name}_perm_com_{i}"`, `i < vk.permutation().commitments().len()` | `vk.permutation().commitments()[i]` (`mod.rs:95-97`, `:128-130`) |

Both the IVC verifier and the generated contract use `vk_name = "self_vk"`
(`aggregation/src/ivc/verifier.rs:69,125`; `SV/src/lowering/artifacts.rs:164,171`).
`from_dual_msm` (`accumulator.rs:90-133`) moves every term labelled `Fixed(i)`,
`Permutation(i)` or `Custom("-G")` into `fixed_base_scalars` under that name, asserting the base
equals the map entry (`:103-116`); all other terms stay in `bases`/`scalars` (`:117-120`).

### 1.3 Evaluation, collapse, check

- `Msm::eval(fb) = Σ_i scalars[i]·bases[i] + Σ_{(k,s) ∈ fixed_base_scalars} s·fb[k]`
  (`msm.rs:149-161`), panicking if a key is missing from `fb` (`:154`).
- `Msm::collapse()` replaces `(bases, scalars)` by `([Σ scalars[i]·bases[i]], [1])` and keeps
  `fixed_base_scalars` (`msm.rs:131-137`). `Accumulator::collapse` does it on both sides
  (`accumulator.rs:210-213`).
- `Accumulator::fully_collapse(fb) = (lhs.eval(fb), rhs.eval(fb))` (`accumulator.rs:217-219`),
  a pair of G1 points.
- `Accumulator::check(params, fb)` (`accumulator.rs:139-149`) evaluates `L = lhs.eval(fb)`,
  `R = rhs.eval(fb)` and calls `DualMSM::new(L, R).check(params)`, which is
  (`proofs/src/poly/kzg/msm.rs:284-300`, `n_g2 = -G2` at `proofs/src/poly/kzg/params.rs:300,314`):

  **check(acc) ⇔ e(L, [τ]₂) · e(R, −[1]₂) = 1 ⇔ e(L, [τ]₂) = e(R, [1]₂).**

  (`s_g2 = [τ]₂`.) The `solidity-verifier-trace` twin (`accumulator.rs:153-173`) only records
  L and R in addition.
- `Accumulator::accumulate(accs)` (`accumulator.rs:223-239`): `r = Poseidon(⊕_i
  as_public_input(accs[i]))`, `rs = (r^i)_i`, each truncated to its low 16 bytes under
  `truncated-challenges` (`:229-230`, `circuits/src/verifier/utils.rs:114-120`); result
  `= accs[0] + Σ_{i≥1} rs[i]·accs[i]` on both sides (`msm.rs:166-181`).
- `Accumulator::trivial(names)` = lhs `([O],[1],{})`, rhs `([O],[1],{n ↦ 0})`
  (`accumulator.rs:182-188`).

---

## 2. Encoding A: point-and-scalar (`AccumulatorEncoding::new`)

### 2.1 Building blocks

**Coordinate** (one BLS12-381 base-field element `c ∈ Fp`), `AssignedField::as_public_input`
(`circuits/src/field/foreign/field_chip.rs:130-139`), parameters `LOG2_BASE = 56`,
`NB_LIMBS = 7` (`circuits/src/field/foreign/params.rs:233-236`), batch size
`F::CAPACITY / 56 = 254/56 = 4`:

1. `v = (c − 1) mod p` as an integer in `[0, p−1]` (subtraction in Fp, so `c = 0 ↦ v = p−1`).
2. `l_0..l_6`: little-endian base-2^56 digits of `v` (`bi_to_limbs`,
   `circuits/src/field/foreign/util.rs:81-100`; panics if `v ≥ 2^392`, unreachable).
3. Chunks of 4, each recombined little-endian (`bi_from_limbs`, `util.rs:104-106`):
   `W0 = l_0 + l_1·2^56 + l_2·2^112 + l_3·2^168` (< 2^224),
   `W1 = l_4 + l_5·2^56 + l_6·2^112` (< 2^168). So `v = W0 + 2^224·W1`.

So `enc(c) = [W0, W1]`, two Fr words, with `W0 = v mod 2^224`, `W1 = v div 2^224`.

**Point** `AssignedForeignPoint::as_public_input(P)` (`circuits/src/ecc/foreign/ecc_chip.rs:226-239`):
`(x, y) = P.coordinates()` or `(0, 0)` for the identity (`:227`), then
`enc(x) ‖ enc(y) ‖ [is_id]` with `is_id ∈ {0,1}` (`:233-234`). Five words. For the identity this is
`enc(0) ‖ enc(0) ‖ [1]`, i.e. `[(p−1) mod 2^224, (p−1) div 2^224]` twice, then 1.

**MSM** `AssignedMsm::as_public_input(m)` (`msm.rs:211-220`): all bases' point words, then all
`scalars`, then `fixed_base_scalars.values()` in BTreeMap (byte-lexicographic key) order. Note the
grouping is *all points, then all scalars*, not interleaved.

**Accumulator** `AssignedAccumulator::as_public_input(acc) = msm(lhs) ‖ msm(rhs)`
(`accumulator.rs:253-261`).

### 2.2 Word layout read by the contract (offset `o`)

Constants: `LIMB_BITS = 56`, `LIMBS = 7`, `LIMBS_PER_WORD = 4`, `IDENTITY_FLAG_WORDS = 1`,
`CARRIED_SCALARS = 2` (`SV/src/lowering/layout/mod.rs:128-144`); `coordinate_words = ceil(7/4) = 2`
(`SV/src/api.rs:115-118`), `point_words = 5` (`api.rs:122-129`), fixed payload 12 words
(`api.rs:88`, `:148-155`).

| index | word | meaning |
|---|---|---|
| o+0, o+1 | `W0(x_L)`, `W1(x_L)` | lhs x, shifted, limbs 0-3 / 4-6 |
| o+2, o+3 | `W0(y_L)`, `W1(y_L)` | lhs y |
| o+4 | `f_L` | lhs identity flag, 0 or 1 |
| o+5 | `s_L` | lhs carried scalar |
| o+6 .. o+9 | `W0(x_R)`, `W1(x_R)`, `W0(y_R)`, `W1(y_R)` | rhs point |
| o+10 | `f_R` | rhs identity flag |
| o+11 | `s_R` | rhs carried scalar |
| o+12+j, j < T | `t_j` | rhs fixed-base scalar for the j-th name in sorted order |

`T = num_instances − (o + 12)` (`api.rs:198-213`), and the builder requires `T = 0` or
`T = 1 + #fixed_commitments + #permutation_commitments` of the verified VK
(`api.rs:222-239`, called at `SV/src/builder/api.rs:49-56`). The contract's tail bases
(`SV/src/lowering/artifacts.rs:143-189`): `("-G", VK G1 base, negate = true)`,
`("self_vk_fixed_com_i", VK fixed commitment i, false)` for `i < T − 1 − #perm`,
`("self_vk_perm_com_i", VK permutation commitment i, false)`, then sorted by the name string
(`artifacts.rs:187`), i.e. `"-G"` first (0x2D sorts before letters), then all `fixed_com_*` in
string order (`…_0, …_1, …_10, …_11, …, …_2, …`), then all `perm_com_*` in string order. The VK
G1 base is `G1Affine::generator()` (`SV/src/lowering/vk.rs:73`). This is the same order as
Rust's BTreeMap for the same names, so it matches `fixed_base_scalars.values()` provided the map
holds exactly those keys.

The LHS has no fixed-base tail in the contract (`T/AccumulatorHelpers.yul:258-302`).

### 2.3 Which Rust function produces it

`AssignedAccumulator::as_public_input(acc)` produces exactly this layout **only when**
(i) `lhs.bases.len() = lhs.scalars.len() = 1`, (ii) `lhs.fixed_base_scalars = ∅`,
(iii) `rhs.bases.len() = rhs.scalars.len() = 1`, and (iv) `rhs.fixed_base_scalars` is empty or has
exactly the key set of `fixed_bases("self_vk", vk)` for the VK the contract verifies. Under (i)
and (iii) the "all points, then all scalars" grouping of `msm.rs:211-220` coincides with
point-then-scalar. No conversion is applied in between; callers collapse first:

- IVC: `Accumulator::accumulate` then `collapse()` (`aggregation/src/ivc/prover.rs:112-113`,
  `:229-230`); the in-circuit public input is the collapsed `next_acc`
  (`aggregation/src/ivc/circuit.rs:205-213`), whose carried scalars are the constant one
  (`circuits/src/verifier/msm.rs:427`), and the RHS tail holds every fixed-base name
  (`circuit.rs:162-172`, `circuits/src/verifier/verifier_gadget.rs:181-206`). So the IVC layout
  is A with `T = 1 + #fixed + #perm`, `s_L = s_R = 1`.
- IVC tree decider test: fully collapsed, `T = 0`, `s_L = s_R = 1`
  (`SV/tests/ivc_keccak_solidity.rs:249-258`, `:260-288`, encoding at `:1123-1127`).

Nothing in the code checks (i)-(iv) when encoding; a violating accumulator is silently read
against the wrong slots.

### 2.4 Inverse (what the words denote)

Define, for words `(a, b)`: `coord(a,b)` is defined iff `a < 2^224`, `b < 2^168`, and
`v = a + 2^224·b ≤ p − 1`; then `coord(a,b) = (v + 1) mod p` (so `v = p−1 ↦ 0`).

Point words `(a0,a1,a2,a3,f)` denote:
- `f = 1`: the identity `O`, **whatever `a0..a3` are** (contract: `T/AccumulatorHelpers.yul:176-187`).
- `f = 0`: `(x,y) = (coord(a0,a1), coord(a2,a3))`, defined iff both are defined,
  `(x,y) ≠ (0,0)`, and `(x,y)` is a point of the prime-order subgroup G1 (checked by G1MSM).
- `f ≥ 2`: nothing.

The whole tail denotes `acc = (Msm([P_L],[s_L],{}), Msm([P_R],[s_R],{n_j ↦ t_j}))` with every word
`< r` (instance check), and evaluates to `L = s_L·P_L`, `R = s_R·P_R + Σ_j t_j·B_j` where
`B_{"-G"} = −G`, `B_{fixed_i} = vk.fixed_commitments[i]`, `B_{perm_i} = vk.permutation_commitments[i]`.

The image of the Rust encoder is strictly smaller than the contract's decode domain: for the
identity, Rust only emits `a0 = a2 = (p−1) mod 2^224`, `a1 = a3 = (p−1) div 2^224`. With
`f = 0`, the encoder's image is exactly the decode domain (the decode is a bijection onto
`G1 \ {O}`; `formal/.../Accumulator.lean:2172` `decodeAccCoord_encode` proves the coordinate
round trip).

---

## 3. Encoding B: point-pair (`AccumulatorEncoding::point_pair`)

### 3.1 Layout

`has_identity_flags = has_carried_scalars = false` for `PointPair` (`SV/src/api.rs:137-145`);
`point_words = 4`, payload 8 words (`api.rs:91`, `:122-129`); any tail is a generation-time
error (`api.rs:201-211`).

| index | word | meaning |
|---|---|---|
| o+0, o+1 | `W0(x_L)`, `W1(x_L)` | lhs x |
| o+2, o+3 | `W0(y_L)`, `W1(y_L)` | lhs y |
| o+4, o+5 | `W0(x_R)`, `W1(x_R)` | rhs x |
| o+6, o+7 | `W0(y_R)`, `W1(y_R)` | rhs y |

Same coordinate codec as §2.1. Flags are replaced by nothing (identity forbidden); carried
scalars by the constant 1 (`T/AccumulatorHelpers.yul:273-277`, `:348-351`); tail by nothing.

### 3.2 Producers

- Moonlight, native: `wrap_acc_public_input((lhs, rhs))` (`ML/aggregation/src/proof_recursion/off_circuit.rs:137-150`)
  returns `None` if either point is the identity, else
  `enc(lhs.x) ‖ enc(lhs.y) ‖ enc(rhs.x) ‖ enc(rhs.y)` via
  `AssignedField<Fq, Base, G1>::as_public_input` (`:154-159`, type at `:18-19`). It is applied to
  `fully_collapse(fixed_bases)` (`off_circuit.rs:119-124`; `ML/full_prover/src/proving.rs:681-685`).
- Moonlight, circuit: `expose_wrap_state_and_next_acc` (`ML/aggregation/src/proof_recursion/context.rs:81-107`)
  asserts `is_id = 0` for both points (`:89-93`, via `assert_not_equal_to_fixed(.., identity)`,
  which is `assert is_id == false`, `circuits/src/ecc/foreign/ecc_chip.rs:519-527`), then exposes
  `as_public_input(x)`, `as_public_input(y)` for each (`context.rs:94-104`). The points come from
  in-circuit `fully_collapse` (`ML/aggregation/src/partial_verification/context.rs:174-181`), so
  there are no implicit scalars in the circuit: the exposed points are `L` and `R` themselves,
  and "scalar = 1" is a convention of the reader.
- midfall test: `point_pair_coordinate_words` (`SV/src/test.rs:387-393`), used with
  `coordinates().unwrap_or((0,0))` (`test.rs:430-438`), so it *does* encode the identity, as
  `enc(0) ‖ enc(0)`, to test rejection.

### 3.3 Inverse

Words `(a0..a7)` denote `(P_L, P_R)` with `P_L = (coord(a0,a1), coord(a2,a3))`,
`P_R = (coord(a4,a5), coord(a6,a7))`, defined iff all four coords are defined, neither point is
`(0,0)`, and both are in G1. The accumulator is `(Msm([P_L],[1],{}), Msm([P_R],[1],{}))`, i.e.
`L = P_L`, `R = P_R`. Since EIP-2537's only identity encoding is `(0,0)`, encoding B denotes
exactly the pairs of non-identity G1 points, and the encoder is a bijection onto them.

### 3.4 Identity

The circuit guarantees non-identity (above). The contract rejects a point that decodes to
`(0,0)` (`T/AccumulatorHelpers.yul:148-153`), which is the only way to name the identity. The
test `point_pair_accumulator_proof_verifies_on_evm` asserts that `encode([O, O])` is rejected
on-chain although `Accumulator::check` accepts it (`SV/src/test.rs:420-428`, `:467-476`).

---

## 4. What the contract checks

Rendered with `r = FR_MODULUS` (`SV/templates/contracts/Halo2Verifier.sol:110`). Calls are, in
order: header and calldata shape (`T/VkLoading.yul:82-113`), `validate_public_accumulator`
(`T/VkLoading.yul:116-132`), instance absorption with the range check
(`T/TranscriptProofParser.yul:55-68`), …, final pairing (`T/FinalPairing.yul`). Any failure
reverts.

### 4.1 Shape (before decoding)

- VK header pins `HAS_ACCUMULATOR`, `ACC_OFFSET`, `NUM_ACC_LIMBS`, `NUM_ACC_LIMB_BITS`
  (`T/VkLoading.yul:84-87`). The kind (A/B) and the tail length are not header fields; they are
  compiled into the template.
- `instances.length = num_instances`, calldata size exact (`T/VkLoading.yul:103-110`).
- Generation-time: 7×56 limbs, `o + payload ≤ num_instances`, B has no tail, A's tail is 0 or
  `1 + #fixed + #perm` (`SV/src/api.rs:166-239`, `SV/src/builder/api.rs:49-56`).

### 4.2 `validate_public_accumulator` (`T/AccumulatorHelpers.yul:227-427`)

Per coordinate, `load_acc_coord(src)` (`:99-127`) with `bits = 56, n = 7, limbs_per_word = 4`:

1. `check_acc_coord_packing` (`:75-96`): `inst[src] < 2^224` and `inst[src+1] < 2^168`
   (used bits 4·56 and 3·56).
2. `load_acc_coord_shifted` (`:35-64`): `v = Σ_{i<7} limb_i·2^{56i}` with
   `limb_i = (inst[src + i div 4] >> 56·(i mod 4)) & (2^56−1)`, split into
   `hi = v div 2^256`, `lo = v mod 2^256` (straddle at limb 4, `:51-58`). Given check 1,
   `v = inst[src] + 2^224·inst[src+1]`.
3. Range (`:102-107`): `hi < BLS_P_HI ∨ (hi = BLS_P_HI ∧ lo ≤ BLS_P_MINUS_ONE_LO)`, i.e. `v ≤ p−1`
   (constants at `NF/block_size_8/Halo2VerifierFee12345B8.sol:193-194`).
4. Sentinel (`:68-70`, `:109-121`): if `v = p−1` then coordinate `0`, else `v + 1` with carry.
5. `hi < 2^128` (`:126`); implied by 3.

`load_acc_point`:
- **A** (`:165-211`): read `flag = inst[src+4]`; require `flag < 2` (`:173`). If `flag = 1`:
  write four zero words (EIP-2537 infinity) and do **not** decode or range-check the coordinate
  words (`:176-187`). If `flag = 0`: decode x and y (`:189-197`), reject decoded `(0,0)`
  (`:202-203`), write `(x_hi, x_lo, y_hi, y_lo)` (`:206-209`).
- **B** (`:135-160`): decode x and y, reject decoded `(0,0)` (`:152-153`), write the point.

Then (`:258-302`): LHS at `o`; `lhs_scalar = inst[o+5]` (A) or 1 (B); one-pair G1MSM
`ACC_LHS := lhs_scalar · P_L` (`:293-301`). This G1MSM is the curve and subgroup check of `P_L`
(EIP-2537 MSM checks subgroup membership; `(0,0)` is accepted as infinity). It runs even when the
point is the flagged identity or the scalar is 0 or 1 (`:284-292`).

RHS (`:324-424`): at `o+6` (A) or `o+4` (B); `rhs_scalar = inst[o+11]` (A) or 1 (B); MSM input
starts with `(P_R, rhs_scalar)` (`:344-367`); then for each tail entry `j` in sorted order:
`t_j' = (r − t_j) mod r` if the base is `-G` else `t_j` (`:381-386`), appended as `(B_j, t_j')`
iff `t_j' ≠ 0` (`:387-393`); one G1MSM writes
`ACC_RHS := rhs_scalar·P_R + Σ_j t_j'·B_j'` (`:402-424`), where `B_{-G}' = +G`, so the `-G` term
is `(r−t)·G = t·(−G)`.

No scalar range check is done in this function. All instance words, including `s_L, s_R, t_j`
and the flags, are checked `< r` before transcript absorption
(`T/TranscriptProofParser.yul:58-63`; rendered at `NF/block_size_8/Halo2VerifierFee12345B8.sol:961`).
EIP-2537 MSM itself does not require scalars `< r`, so this global check is the only one.

### 4.3 Final pairing (`T/FinalPairing.yul:14-83`)

With `K_L = PAIRING_LHS` (the opening proof side, "π") and `K_R = PAIRING_RHS` (the combined
commitment side) (`:68-79`):

1. Preimage at `batch_ptr` (`:16-23`), 0x220 = 544 bytes
   (`SV/src/lowering/layout/mod.rs:160`, asserted `:719`):
   `TAG(32) ‖ eip(K_R)(128) ‖ eip(K_L)(128) ‖ eip(R)(128) ‖ eip(L)(128)`, where
   `eip(P) = 0^16 ‖ x_BE(48) ‖ 0^16 ‖ y_BE(48)` and `eip(O) = 0^128`, `L = ACC_LHS`,
   `R = ACC_RHS` (the evaluated points of §4.2). **Order is rhs before lhs on both pairs.**
2. `TAG` is the 29-byte literal `0x70616972696e672d62617463682d6163632d6b7a670000000000000000`
   (`layout/mod.rs:148-150`) stored with `mstore`, so the hashed word is
   `0x00 0x00 0x00 ‖ "pairing-batch-acc-kzg" (21 bytes) ‖ 0x00×8`. The comment at
   `layout/mod.rs:148` ("right-padded to one EVM word") does not describe that word.
3. `α = keccak256(preimage) mod r`, then `α := 1` if `α = 0` (`:27-28`).
4. `K_R := K_R + α·R`, `K_L := K_L + α·L` (G1MSM then G1ADD, `:30-61`).
5. `ec_pairing(K_R, K_L)` (`:80`, `T/AssemblyHelpers.yul:213-232`):
   `e(K_R + α R, [1]₂) · e(K_L + α L, −[τ]₂) = 1`, using the VK's `G2_BASE` and
   `NEG_S_G2_BASE`.

Writing `X = e(K_R,[1]₂)·e(K_L,−[τ]₂)` (the proof's equation) and
`Y = e(R,[1]₂)·e(L,−[τ]₂)` (the accumulator's; `Y = 1 ⇔ check`), the contract accepts iff
`X · Y^α = 1`.

Rendered confirmation (encoding B only): `NF/block_size_8/Halo2VerifierFee12345B8.sol:670-695`
(`load_acc_point`), `:708-800` (validate, offset `0x160` = word 11, 19 instances `:850,871`),
`:3430-3431` (tag and `keccak256(batch_ptr, 0x0220)`). No dump renders encoding A with
`validate_public_accumulator`: the four `SV/target/*-fixture-dump/Halo2Verifier.sol` contain
the A-variant helper `load_acc_point(..) -> ok, is_id` (`:704`) but no accumulator
(`validate_public_accumulator` count 0).

---

## 5. What the Rust side checks

Three different "Rust" verdicts exist in the code:

| caller | what | pairings |
|---|---|---|
| `IvcVerifier::verify_final` (`aggregation/src/ivc/verifier.rs:111-151`) | `vk_repr` equality (`:119-121`), `decider` (`:123-125`), `pi = format_instance(instance)` (`:129-130`, layout `circuit.rs:125-131`), `prepare` + `assert_empty` (`:132-141`), `proof_acc = from_dual_msm(..)` (`:143`), `final = accumulate([proof_acc, instance.acc])` (`:145`), `final.check(params, fixed_bases)` (`:146`) | **one, batched** with `r = Poseidon(as_public_input(proof_acc) ‖ as_public_input(instance.acc))`, truncated to 128 bits under `truncated-challenges`; the proof side has weight 1, the instance accumulator weight `r` |
| midfall solidity tests (`SV/tests/ivc_keccak_solidity.rs:1018-1022` and `:1079-1089`; `SV/src/test.rs:362-375`, `:498-508`) | `final_acc.check(params, {})` and, separately, `zk_stdlib::verify` / `prepare(..).verify(..)` of the outer proof | **two, separate** |
| Moonlight `verify_wrap_proof` (`ML/full_prover/src/proving.rs:138-178`) | `canonical_wrap_public_inputs(state, final_acc) == public_inputs` (`:152-156`; `None` if a point is the identity), `DualMSM(L, R).check` (`:158-164`), then the proof (`:168-177`) | **two, separate** |

Rust never decodes accumulator words: in every case the accumulator is a structured value
(`IvcInstance.acc`, `TreeDeciderInstance.final_acc`, `WrapProof.final_acc`) and the public inputs
are *recomputed* from it by the encoder. So "Rust accepts `inst`" means: there exists a
structured accumulator whose encoding is the accumulator part of `inst` and which passes the
check(s).

Rust-only checks (the contract lacks them): `vk_repr` and `decider` (IVC); the equality
"public inputs = encode(structured accumulator)" (Moonlight `:152`), which in Rust is a
definition rather than a check. Contract-only checks (Rust lacks them): packing bits, `v ≤ p−1`,
flag `< 2`, decoded `(0,0)`, curve and subgroup membership via G1MSM, every word `< r`. These are
exactly the conditions that make the words lie in the encoder's image (except the identity
coordinate words under A, §6 D1).

---

## 6. Differences in verdict

"Contract" = `validate_public_accumulator` plus the batched pairing, restricted to the
accumulator. "Rust" = decode by the inverse of the encoder (§2.4, §3.3), then
`Accumulator::check`; where the encoder has no preimage, Rust has no accumulator and rejects.

| # | input | contract | Rust | citation |
|---|---|---|---|---|
| D1 | A, `f = 1`, coordinate words not the encoding of `p−1` (any values `< r`, even with unused high bits) | accepts the side as `O` | no preimage → rejects | `T/AccumulatorHelpers.yul:176-187`; `ecc_chip.rs:227`; test `SV/src/test.rs:286-376` (accepts `inst[0] = 2^230`) |
| D2 | B, a side encoding `(0,0)` (the image of `O` under `enc`) | rejects | if both sides are `O`: `check` accepts (`e(O,·)=1`); if only one: `check` rejects | `T/AccumulatorHelpers.yul:148-153`; `SV/src/test.rs:420-428,471-475`. Moonlight's native verifier rejects too (`off_circuit.rs:139-141`, `proving.rs:152-156`) |
| D3 | A or B, packed word with unused high bits; `v ≥ p` | rejects | no preimage → rejects | `:75-96`, `:102-107` |
| D4 | A, `f ∉ {0,1}` | rejects | no preimage | `:170-174` |
| D5 | A, `f = 0` and decoded `(0,0)` | rejects | no preimage (`O` is always encoded with `f = 1`) | `:202-203`; `ecc_chip.rs:233-234` |
| D6 | any word `≥ r` (scalar, tail, flag, limb word) | rejects | `Fr` cannot hold it | `T/TranscriptProofParser.yul:63` |
| D7 | decoded point not on curve or not in G1 | rejects (G1MSM fails) | the encoder is applied to G1 elements only, so no preimage; Rust itself never checks membership | `:293-301`, `:402-424` |
| D8 | proof equation `X ≠ 1` and accumulator equation `Y ≠ 1`, with `X·Y^α = 1` | accepts | rejects (two separate checks) | `T/FinalPairing.yul:27-28,80`. If exactly one of `X, Y` is 1, `X·Y^α ≠ 1` for every `α ≠ 0` (Gₜ has prime order r), and `α ≠ 0` is forced, so the contract rejects. When both fail there is exactly one `α ∈ Fr*` that accepts. |
| D9 | same as D8 against `verify_final` | accepts iff `X·Y^α = 1` | accepts iff `X'·Y^{r'} = 1` with `r'` the truncated Poseidon value (and `X'` the proof's DualMSM with fixed-base terms) | different scalar, different hash, different preimage |
| D10 | A, accumulator violating §2.3 (i)-(iv) (non-collapsed MSM, LHS fixed scalars, partial RHS key set, other prefix sorting before `-`) | reads the words in the wrong slots | encodes something else | `msm.rs:211-220`; `artifacts.rs:143-189` |
| D11 | A, tail `-G` term | `(r − t) mod r` times `+G` | `t` times `−G` | equal; `t < r` is guaranteed by D6, so `(r−t) mod r = −t`. `AccumulatorHelpers.yul:385`; `mod.rs:119` |
| D12 | A, zero tail scalar | omitted from the MSM | `0·B` | equal value |

Non-differences worth stating: with `f = 0` and canonical words, the decode equals the
encoder's preimage; the carried scalars of A are read and used as is, so a non-unit scalar
changes `L`/`R` identically on both sides; identity under A with scalar anything gives `O` on
both sides.

Outside the accumulator, but in the same verdict: the contract does not check `inst[0] = vk_repr`
or the decider; `verify_final` does (`verifier.rs:119-125`).

---

## 7. The Lean port

### 7.1 What exists (`formal/Midfall/Reference/Exec/Accumulator.lean`, ported from `7730c420`)

Signatures, verbatim:

```lean
inductive AccumulatorEncodingKind where
  | pointAndScalar
  | pointPair
  deriving BEq                                                    -- :170-177

structure AccumulatorEncoding where
  offset : Nat
  numLimbs : Nat
  numLimbBits : Nat
  kind : AccumulatorEncodingKind                                  -- :181-189

def pointWords (enc : AccumulatorEncoding) : Nat :=
  2 * enc.coordinateWords + accIdentityFlagWords                  -- :216-217

def encodeAccCoordWords (enc : AccumulatorEncoding) (c : Nat) : Array Word256   -- :340
def decodeAccCoord (enc : AccumulatorEncoding) (inst : Array Word256) (src : Nat) :
    Option (Nat × Nat)                                            -- :390
def loadAccPoint (enc : AccumulatorEncoding) (inst : Array Word256) (src : Nat) :
    Option (Bytes × Bool)                                         -- :428

structure AccMsm (F G₁ : Type) where
  bases : Array G₁
  scalars : Array F
  fixedBaseScalars : Array (String × F)                           -- :509-515

def AccMsm.asPublicInput ... (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (m : AccMsm (Fr p) G₁) : Array Word256                        -- :683-694

structure KzgAcc (F G₁ G₂ Gₜ : Type) where
  lhs : AccMsm F G₁
  rhs : AccMsm F G₁                                               -- :716-720

def KzgAcc.check ... (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fixedBases : Array (String × G₁)) : Bool                     -- :817-827

def KzgAcc.asPublicInput ... (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Array Word256                  -- :904-913

def decodeAcc {G₁ G₂ Gₜ : Type}
    (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (fixedBases : Array (AccFixedBase G₁)) (inst : Array Word256) :
    Option (KzgAcc (Fr p) G₁ G₂ Gₜ)                               -- :1009-1012

def alphaOf {G₁ : Type}
    (H : Bytes → H256) (vkDigest : Word256) (codec : G1Codec G₁)
    (kzgLhs kzgRhs accLhs accRhs : G₁) : Fr p                     -- :1068-1070

def batchedCheck ...
    (params : ParamsVerifierKZG G₁ G₂) (alpha : Fr p)
    (d : DualMSM (Fr p) G₁ G₂ Gₜ) (a : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (fixedBases : Array (String × G₁)) : Bool                     -- :1090-1101
```

Also `fixedBases` (`:554`, rust `mod.rs:111-133`), `fixedBaseNames` (`:567`), `AccMsm.eval`
(`:611`, `msm.rs:139-161`), `AccMsm.collapse` (`:633`, `msm.rs:126-137`),
`KzgAcc.fromDualMsm` (`:765`, `accumulator.rs:82-133`), `trivial` (`:835`), `collapse` (`:843`),
`fullyCollapse` (`:852`), `accumulate` with `r` as an argument (`:878`), and the round-trip
lemmas `decodeAccCoord_encode` (`:2172`), `loadAccPoint_encode` (`:2570`),
`fixedScalarCount_exact` (`:274`).

Claimed Rust lines: header `:8-24`; per-definition `rust:` docstrings. The line numbers are those
of `7730c420` (e.g. `AccumulatorHelpers.yul:190-371`, `layout/mod.rs:288-348`), not of this
worktree.

### 7.2 Where it disagrees with this worktree

1. `pointWords` always adds the flag word (`:216-217`) and `loadAccPoint` always reads a flag
   (`:431-433`). For `pointPair` this is the 10-word layout of `7730c420`, not the 8-word
   non-identity layout of §3. There is no rejection of decoded `(0,0)` for a flag-less point
   because there is no flag-less point.
2. `alphaOf` includes `vkDigest` and the hash is over 0x240 bytes (`:139-154`, `:1071-1072`); the
   current contract hashes 0x220 bytes without it (§4.3).
3. `decodeAcc` checks scalars `< p` itself (`:1028-1029`). That still matches the contract's
   overall verdict (D6) but the check now lives in `TranscriptProofParser.yul:63`.
4. The `decodeAcc` "decode" is the contract's: it accepts any coordinate words under `f = 1`
   (`:428-433`, noted at `:997-1004`).

### 7.3 Missing to state "`inst`, read under A or B, denotes an accumulator passing Rust's `check`"

- A Rust-side decoder or, equivalently, an "in the encoder's image" predicate: there is
  `KzgAcc.asPublicInput` (encoder) and `decodeAcc` (contract decoder), but no statement of the
  form `∃ a, collapsedShape a ∧ inst[o..] = encodeAccInstances enc codec a ∧ a.check params fb`.
- The collapsed-shape predicate (§2.3 (i)-(iv)) and the requirement that the RHS fixed-scalar key
  set equals `fixedBases "self_vk" vk.fixed vk.perm`.
- The flag-less point-pair encoder: `asPublicInputPoint` (`:654-666`) always appends the flag;
  B needs `encodeAccCoordWords x ++ encodeAccCoordWords y` with a non-identity side condition.
- The link between the contract's `AccFixedBase` list (positive `G`, `negate`) and Rust's
  `fixedBases` (`−G`): a lemma that `decodeAcc` with the generator's list evaluates like the
  Rust accumulator with `fixedBases "self_vk"`.
- The Poseidon sponge for `verify_final`'s `r` (`:859-870`); only needed if `accumulatorOk` is
  to follow `verify_final` rather than the two-separate-checks form of SPEC §2.3.
- Concrete G1 membership: `codec.ofEip?` stands for G1MSM's curve/subgroup check, which is an
  assumption on `G1Codec`.

---

## Proposed statement

Fix: `p` the BLS12-381 base modulus, `r` the scalar modulus, `G` the G1 generator,
`[1]₂, [τ]₂` from the verifier params, `vk` the verified VK with fixed commitments
`F_0..F_{m−1}` and permutation commitments `Q_0..Q_{k−1}`, offset `o`, and `inst` the
`num_instances` public-input words, every word `< r`.

**Coordinate.** For words `a, b`: `coord(a,b) = (a + 2^224·b + 1) mod p` if `a < 2^224`,
`b < 2^168`, `a + 2^224·b ≤ p − 1`; undefined otherwise.

**Point (no flag).** `pt(a0,a1,a2,a3) = (coord(a0,a1), coord(a2,a3))` if both are defined, the
pair is not `(0,0)`, and it is an affine point of G1 (on the curve and of order r); undefined
otherwise.

**Canonical identity words.** `ID = (P mod 2^224, P div 2^224, P mod 2^224, P div 2^224)`
with `P = p − 1`.

**Rust check.** For G1 points `L, R`: `check(L, R) :⇔ e(L, [τ]₂) = e(R, [1]₂)`
(`accumulator.rs:139-149`, `kzg/msm.rs:284-300`).

**Encoding A** (`AccumulatorEncoding::new(o, 7, 56)`), `T = num_instances − o − 12`,
`T ∈ {0, 1 + m + k}`, names `n_0 < … < n_{T−1}` the string-sorted list of `"-G"`,
`"self_vk_fixed_com_i"` (i < m), `"self_vk_perm_com_i"` (i < k), and `B("-G") = −G`,
`B("self_vk_fixed_com_i") = F_i`, `B("self_vk_perm_com_i") = Q_i`.
For a side starting at `q`: `side(q) = O` if `inst[q+4] = 1` and
`inst[q..q+3] = ID`; `side(q) = pt(inst[q..q+3])` if `inst[q+4] = 0`; undefined otherwise.

  `accumulatorOk_A(inst) :⇔` `side(o)` and `side(o+6)` are defined, and with
  `L = inst[o+5]·side(o)` and `R = inst[o+11]·side(o+6) + Σ_{j<T} inst[o+12+j]·B(n_j)`,
  `check(L, R)`.

This is "the words are `as_public_input(acc)` for some collapsed accumulator `acc` with
`acc.check(params, fixed_bases("self_vk", vk))`". The contract instead accepts `side(q) = O`
for `inst[q+4] = 1` and any `inst[q..q+3]` (D1); a reviewer must choose whether the formal
statement follows Rust (above) or the contract (drop the `= ID` conjunct).

**Encoding B** (`AccumulatorEncoding::point_pair(o, 7, 56)`), `num_instances = o + 8`:

  `accumulatorOk_B(inst) :⇔` `L = pt(inst[o..o+3])` and `R = pt(inst[o+4..o+7])` are defined
  (hence both non-identity) and `check(L, R)`.

This is Moonlight's `canonical_wrap_public_inputs = Some(inst) ∧ DualMSM(L,R).check`
(`proving.rs:152-164`). Plain `Accumulator::check` on the decoded pair would additionally accept
`L = R = O` (D2); the circuit and Moonlight's verifier exclude it.

**Composition.** SPEC §2.3 conjoins the KZG verdict and `accumulatorOk` (two separate checks).
The contract checks `X·Y^α = 1` (§4.3); the two agree except on D8, a set fixed by one keccak
value per pair of failing equations.

### Open questions

- **Q1.** Target commit: the Lean port follows `7730c420` (flagged point pair, `vk_digest` in α,
  in-function scalar checks); this worktree and the deployed Nightfall contracts follow the
  flag-less layout without `vk_digest`. Which is the spec's target?
- **Q2.** Under A, should the identity require the canonical coordinate words (Rust's image) or
  accept any words (contract, and the circuit's "can be anything", `ecc_chip.rs:167-169`)?
- **Q3.** Which Rust verdict is the reference: two separate checks (tests, Moonlight, SPEC §2.3)
  or `verify_final`'s Poseidon-batched check with 128-bit truncated `r`? They differ on D8/D9.
- **Q4.** The circuit's coordinate public inputs are `normalize`d, which returns well-formed
  rather than canonical limbs (`field_chip.rs:1438-1448`, bounds `:236-251`): a coordinate
  `c−1+p < 2^381` has a second well-formed representation. Can the IVC or Moonlight circuit
  expose it? If yes, the contract rejects (D3) a proof the circuit accepts (completeness only).
- **Q5.** The generator does not check that the RHS fixed-scalar names are `"self_vk_…"` or that
  the LHS has no fixed scalars; these are preconditions on the producer (§2.3). Should
  `accumulatorOk_A` carry them as hypotheses on the generator input?
- **Q6.** Rust's `Accumulator` holds `G1Projective` values that are never subgroup-checked on the
  verify path; is "every accumulator point is in G1" an assumption of the reference (so D7 is
  not a difference), or must it be stated?
- **Q7.** No rendered contract with encoding A and a non-empty tail exists to confirm §4.2's
  tail loop; only the template was read.
- **Q8.** `verify_final` checks `vk_repr` and the decider; the contract checks neither. Outside
  the accumulator, but part of "IVC proof accepted".
