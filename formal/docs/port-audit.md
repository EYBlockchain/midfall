# Reference port audit: Lean against Rust, definition by definition

- **Rust:** commit `33281c58`, the commit this worktree is on.
- **Lean:** `formal/Midfall/Reference/` as it stands in the working tree.
- **Date:** 2026-12-21.
- **Scope:** read-only. No Lean or Rust was changed, nothing was built, and no proof was audited.
- **Paths:** Lean paths are relative to `formal/Midfall/Reference/` unless they say otherwise. Rust paths are relative to the repository root.
- **Line numbers:** Rust line numbers are at `33281c58`. Lean line numbers are at the time of reading.

## Coverage

The audit was split into four slices, and each was read against its Rust counterpart.

**Read in full (the definitions; KATs skimmed, theorems not audited):**

- Verifier core: `Exec/Verifier.lean`, `Exec/Linearization.lean`, `Exec/Query.lean`, `Exec/VerifyingKey.lean`, `Exec/Features.lean`, `Exec/Types.lean`, `Exec/Error.lean`.
- Arguments and arithmetic: `Exec/Permutation.lean`, `Exec/Logup.lean`, `Exec/Domain.lean`, `Exec/Arith.lean`.
- Transcript and codecs: `Exec/Transcript.lean`, `Common/Codec.lean`, `Common/Curve.lean`, `Common/Word.lean`, `Common/Keccak.lean`.
- KZG and MSM: `Exec/Kzg/Msm.lean`, `Exec/Kzg/Params.lean`, `Exec/Kzg/MultiOpen.lean`, `Exec/Kzg/Utils.lean:1-255`, `Exec/Pcs.lean`.
- Accumulator: `Exec/Accumulator.lean:156-1145`, `AccumulatorVerdict.lean:1-346`.
- Entry points: the definitions of `Verdict.lean`, `Accepts.lean:40-123`, and `Exec/Native.lean:1-50` and `:160-294`.

**Rust read for the comparison:**

- `proofs/src/plonk/verifier.rs` (all of it).
- `plonk/mod.rs:1-608`.
- `plonk/linearization/verifier.rs`.
- `plonk/permutation.rs` and `plonk/permutation/verifier.rs`.
- `plonk/logup/verifier.rs` and `plonk/logup.rs:140-483`.
- `plonk/trash.rs` and `plonk/trash/verifier.rs`.
- `plonk/error.rs` and the `VerifierTrace` struct in `plonk/traces.rs`.
- The verifier-path parts of `plonk/circuit.rs`.
- `poly/query.rs`; `poly/domain.rs:1-480`; `poly/kzg/msm.rs`, `poly/kzg/utils.rs`, `poly/kzg/mod.rs:1-148` and `:318-575`, `poly/kzg/params.rs:260-322`.
- `transcript/mod.rs` and `transcript/implementors.rs`.
- `utils/arithmetic.rs:50-320`.
- In the curves crate: `fq.rs:439-520` and `:739-750`, and `g1.rs:355-400` and `:755-790`.
- In the circuits crate: `circuits/src/verifier/accumulator.rs:1-300`, `msm.rs:30-243`, `mod.rs:20-160` and `utils.rs:114-120`.
- `proofs/solidity-verifier/src/api.rs:1-240` and `src/test.rs:285-370`.
- ff-0.13.1: `batch.rs`, `pow_vartime` and `from_str_vartime`.
- The Cargo feature tables of `proofs`, `proofs/solidity-verifier`, `aggregation`, `circuits` and `zk_stdlib`.

**Sampled:**

- `Exec/Circuit.lean`, lines 110-590, 729-1380 and 1540-1800. This covers expressions, queries, the `ConstraintSystem` fields and accessors, `degree`, `blindingFactors`, `phases`, the LogUp chunking helpers and the verifier evaluation callbacks.
- `Exec/Trash.lean:1-200`: the code, not the KATs.
- `Exec/Poly.lean`: the code and the skip notes; the KATs were skimmed.
- `Common/Bytes.lean:15-112`: the definitions only.
- `Exec/TranscriptLog.lean`, `Exec/TranscriptLogSized.lean` and `Exec/NativeIffMsgs.lean`: the definition lists, `verifyShape`, and the statement of `verifyShape_iff_msgs_hash`.
- The field list of `Spec/Assumptions/Codec.lean` `G1CodecLaws`.

**Not reached:**

- `Exec/Circuit.lean:590-729`: the `Expression` operator instances, on the keygen side.
- `Exec/Circuit.lean:1380-1540`: selector conversion, which is the VK-construction path.
- `Exec/Circuit.lean:1800-2201`: KATs.
- `Exec/Accumulator.lean:1146-2767`: comments, KATs and proofs.
- `Exec/Kzg/GSMul.lean`, which has theorems only.
- `Exec/Native.lean:52-160`: a historical comment block.
- `Common/Json.lean`, which is not on the verifier path.
- `Calldata/Codec.lean` and `Calldata/Layout.lean`: the calldata codec, which models the contract and the repacker, not the Rust verifier.
- `Verdict.repack`.
- The contract-side models in `Exec/Accumulator.lean` (`decodeAccCoord`, `loadAccPoint`, `decodeAcc`, `alphaOf`, `batchedCheck`). They were compared with the layout description in `api.rs` only, never with the Yul.
- `Theory/`.
- `Spec/Exclusions.lean` itself. The four definitions it uses (`Verifier.linearize`, `Verifier.readAlgebra`, `parseTrace`, `Logup.expressions`) were audited.
- `proofs/src/plonk/evaluation.rs`. It is the prover's evaluator; the verifier's evaluation is `plonk/mod.rs:530-541`, which was audited.
- `utils/helpers.rs` and `poly/commitment.rs` beyond the `Guard` trait.
- The blst C sources, which are not in the tree and could not be fetched (no network).
- Every theorem.

There is no `proofs/src/plonk/vanishing/` at this commit. The quotient is handled at `verifier.rs:287-291` and in `plonk/linearization/verifier.rs`, and both were audited.

## Findings

The findings are ordered by severity.

**Classes:**

- **WRONG:** the behaviour differs.
- **UNMODELLED:** Rust behaviour that has no counterpart in the Lean.
- **ASSUMED:** the Lean takes as a parameter something the Rust computes.
- **STALE:** a citation or comment is out of date; the behaviour is the same.
- **UNCLEAR:** could not be decided.

**Summary.** The order of transcript operations was checked statement by statement from `parse_trace` to the final `π` read, and it agrees. The same holds for the order of checks, the error collapse to `Error::Opening`, and every argument identity: permutation, LogUp, trash, linearization and the KZG multi-open. One finding changes behaviour on proofs Rust produces: F1, and only under a build profile. Four findings are values the port takes as free parameters where Rust fixes them (F3 to F6). The theorems must pin these values, or the reference verdict is not Rust's verdict.

### F1. WRONG (depends on the build profile): the dummy-query switch is tied to the wrong cargo feature

**Lean:**

- `Exec/Features.lean:16-17`: `outerFewerPointSets` is documented as `rust: feature "outer-fewer-point-sets"`.
- `Exec/Features.lean:21-34`: `Features.solidity` sets `outerFewerPointSets := false`. Its docstring says `in-circuit-fewer-point-sets` "affects the recursive verifier circuits, not the Solidity-facing proof layout".
- `Exec/Kzg/MultiOpen.lean:253-256` (`phaseA`):

  ```lean
  if feat.outerFewerPointSets && fewerPointSetsRuntime then
    MultiPrepare.addDummies (G₂ := G₂) (Gₜ := Gₜ) g1 queries
  ```

  The comment at `:247-252` says the branch "is dead" in the deployed profile.

**Rust:**

- `proofs/src/poly/kzg/mod.rs:331-334` gates the dummy queries on midnight-proofs' own feature:

  ```rust
  #[cfg(feature = "fewer-point-sets")]
  let queries = if fewer_point_sets_enabled() {
  ```

- `mod.rs:35-36` sets the runtime switch to true by default:

  ```rust
  static ENABLED: Cell<bool> = const { Cell::new(true) };
  ```

- Three crate features turn the cfg on:
  - `proofs/solidity-verifier/Cargo.toml:82`: `outer-fewer-point-sets = ["midnight-proofs/fewer-point-sets"]`.
  - `proofs/solidity-verifier/Cargo.toml:80`: `in-circuit-fewer-point-sets = ["midnight-aggregation/in-circuit-fewer-point-sets"]`.
  - `aggregation/Cargo.toml:55-56`: `in-circuit-fewer-point-sets = [ "midnight-proofs/fewer-point-sets", ...`.

**What differs:**

- Cargo unifies features, so there is a single `midnight-proofs`. The profile that `Features.solidity` calls production (`evm,truncated-challenges,in-circuit-fewer-point-sets`) therefore compiles the dummy-query pass into the outer verifier.
- In Rust that pass then runs, unless the caller scopes the runtime switch off. The IVC test does scope it, to `OUTER_FEWER_POINT_SETS_ENABLED = cfg!(feature = "outer-fewer-point-sets")` (`proofs/solidity-verifier/src/lib.rs:51`, `tests/ivc_keccak_solidity.rs:1036,1058`); that value is false.
- The entry point the verdict models, `proofs/solidity-verifier/src/test.rs:340-367`, does not scope the switch.
- The Lean gate is false at `Features.solidity` whatever `E.fewerPointSetsRuntime` holds.

**Input on which they differ:** a circuit for which `compute_dummy_queries` is non-empty, verified under that profile with the switch at its default. One commitment opened at two points and another at one point is enough. Rust reads one scalar per dummy query before squeezing `x1` (`mod.rs:341`); the Lean reads none.

**Consequence:** on such circuits each side rejects proofs the other accepts. The two agree under the default features of `solidity-verifier`, which is what `test.rs` builds with. They also agree for the IVC pipeline, which scopes the switch to false.

**What decides it:** the deployed feature set (the known `TODO(BASELINE)`, `Features.lean:29`), and whether the native verifier being modelled runs inside `scoped_fewer_point_sets(false)`.

**Fix in the model:**

- The flag should mean "midnight-proofs `fewer-point-sets` is compiled in", derived from all three crate features.
- The Reference should pin `E.fewerPointSetsRuntime` to the scoped value and say so.
- `outerSingleHCommitment` has the same unification question: midnight-proofs `single-h-commitment` is also enabled by the single-h features of `aggregation`, `circuits` and `zk_stdlib`. None of them is in the production profile.

### F2. ASSUMED: the verifying key's derived fields are free inputs

**Lean:**

- `Exec/VerifyingKey.lean:41-57`: `domain : EvaluationDomain Fr`, `csDegree : Nat` and `transcriptRepr : Fr` are plain fields.
- `fromParts` (`:65-69`) takes `csDegree` and `transcriptRepr` as arguments.
- `WellFormed.domainConsistent` (`:136-137`) pins only `n = 2^k` and `quotientPolyDegree = csDegree - 1`; `csDegreeMatches` pins `csDegree`.

**Rust:**

- `proofs/src/plonk/mod.rs:175` computes the domain: `let domain = EvaluationDomain::new(cs.degree() as u32, k.into());`.
- `:233` computes `let cs_degree = cs.degree();`.
- `:245-277` computes the transcript representation: Blake2b-512 over the pinned VK's `Debug` text, then `F::from_uniform_bytes`.

**What differs:** nothing ties `omega`, `omegaInv`, `barycentricWeight`, `extendedK` or `transcriptRepr` to Rust's values. The port's `EvaluationDomain.new` (`Exec/Domain.lean:119`) is faithful, but only KATs call it.

**Input on which they differ:** a VK whose domain has `omegaInv := omega`. Then `rotateOmega x (-r)` (`Domain.lean:226`) gives `x·ω^r` where Rust gives `x·ω^-r`. That changes `x_last` (`Permutation.lean:271`) and every `l_i` (`Domain.lean:245`). Any other `transcriptRepr` changes every challenge.

**Consequence:** the verdict is Rust's only if the imported VK carries Rust's derived values. The statements must pin them, or quantify only over VKs produced by Rust.

### F3. ASSUMED: `F::DELTA` and the field constants are environment parameters

**Lean:**

- `Exec/Permutation.lean:373` (`expressions … (delta : Fr p)`) and `Exec/Verifier.lean:282-285` take `delta` as an argument. It is supplied as `VerifierEnv.delta` (`Exec/Native.lean:38-45`) and as `E.delta` (`Spec/Exclusions.lean:238`).
- `FieldConsts` (`Exec/Arith.lean:64`) is `E.field`.

**Rust:** `proofs/src/plonk/permutation.rs:262` and `:276` use `<F as PrimeField>::DELTA`, a constant of the field. Truncation reads `F::NUM_BITS`.

**What differs:** no file under `Spec/Assumptions` gives a value or a property of `delta`. `FieldConsts` is pinned by order facts only (`Spec/Assumptions/TwoAdicity.lean:227`), not by value.

**Input on which they differ:** any `E.delta ≠ GENERATOR^(2^S)`. The right-hand product `z·∏(p + β·δ^i·x + γ)` of the permutation identity then differs.

**Consequence:** the Lean accepts where Rust rejects, or the reverse, unless the statements pin `E.delta` and `E.field` to the BLS12-381 scalar field.

### F4. ASSUMED: `ParamsVerifierKZG` is three unrelated G2 points

**Lean:**

- `Exec/Kzg/Params.lean:18-25` has three independent `G₂` fields.
- `DualMSM.check` (`Exec/Kzg/Msm.lean:222-232`) uses `sG2Prepared` and `nG2Prepared`.
- `Reference.verify` and `accumulatorOk` take `params` as an argument.

**Rust:**

- `proofs/src/poly/kzg/params.rs:313-321` (`verifier_params`) sets `n_g2_prepared = -self.g2` and `s_g2_prepared = s_g2`. `test.rs` uses this constructor.
- `read` (`params.rs:296-307`) uses `-G2Affine::generator()` instead.

**What differs:** nothing forces `nG2Prepared = g2⁻¹` or `sG2Prepared = sG2`. The constructors `ofParams` and `read` are faithful; the structure literal is not constrained.

**Consequence:** the pairing check is Rust's only at `params = ofParams g2 sG2`. The statements must pin the constructor; `rustPairingCheck_iff_spec` takes it as a hypothesis. The `read`/`verifier_params` hazard is already recorded in the `Params.lean` docstring.

### F5. ASSUMED: the G1 codec is a parameter, and nothing ties `ofCompressed?` or `toEip` to blst

**Lean:**

- `Common/Codec.lean:81-85` (`G1Codec`) and `Exec/Transcript.lean:65-69` (`hashableG1 c`).
- `VerifierEnv.g1` (`Exec/Native.lean:38-45`).
- `G1CodecLaws` (`Spec/Assumptions/Codec.lean`) pins the widths, the shape of `toEip` (`16 zero ‖ x(48) ‖ 16 zero ‖ y(48)`, and the identity as `0^128`) and `ofEip_toEip`. It does not pin the decoder.

**Rust:**

- `proofs/src/transcript/implementors.rs:305-312` decodes with `Option::from(Self::from_bytes(&bytes))`.
- That calls `curves/src/bls12_381/g1.rs:762-764` (`Self::from_compressed(&bytes.0)`), which is `:369-372`:

  ```rust
  from_compressed_unchecked(bytes).and_then(|p| CtOption::new(p, p.is_on_curve() & p.is_torsion_free()))
  ```

  It checks a canonical x, the flag bits and the infinity encoding, and requires the point to be on the curve and in the subgroup.

**Consequence:** with the concrete codec there is no difference. But `Verdict.verify` quantifies over any `E`, so the verdict is Rust's only once `E.g1` is pinned to blst's decoder and to the affine coordinates of the same curve.

This extends inventory §11.8 (`ofEip?`) to `ofCompressed?` and `toEip`.

### F6. UNCLEAR: scalar canonicity, `frOfRepr?` against `blst_scalar_fr_check`

**Lean:** `Common/Codec.lean:38-39`:

```lean
if b.size == 32 && bytesToNatLE b < p then some … else none
```

**Rust:** `curves/src/bls12_381/fq.rs:507-508` calls `Self::from_bytes_le(&repr)`, which is `:739-741`:

```rust
Choice::from(unsafe { blst_scalar_fr_check(&blst_scalar { b: *bytes }) as u8 })
```

**Same if and only if** `blst_scalar_fr_check(a)` is exactly `a < r`, including `a = 0`. The blst source is not in the tree. If blst rejected zero, the Lean would accept a proof carrying a zero scalar that Rust rejects.

**What decides it:** reading `blst/src/exports.c` at the pinned blst version. The conformance replay agrees on 72 scalars, none of them at a boundary.

### F7. WRONG (off-domain): an unfilled advice or challenge slot faults where Rust carries on with a default

**Lean:** `Exec/Verifier.lean:85-92` (`scatterIndexed`, used at `:168-173`):

```lean
| none => .error (Fault.panic site)
```

**Rust:** `proofs/src/plonk/verifier.rs:108-110` starts from defaults:

```rust
vec![vec![CS::Commitment::default(); vk.cs.num_advice_columns]; num_proofs];
let mut challenges = vec![F::ZERO; vk.cs.num_challenges];
```

The slots are then written only through `zip` (`:114-115`, `:127-128`), over `phases()` = `0..=max(advice_column_phase)` (`circuit.rs:2435-2439`).

**Input on which they differ:** a constraint system with `numChallenges = 1`, `challengePhase = #[⟨1⟩]` and every advice column in phase 0. Rust leaves the challenge at 0 and continues; the Lean returns `Fault.panic`. The same happens when `advice_column_phase.len() < num_advice_columns`.

**Consequence:** the Lean rejects where Rust may accept, but only for keys Rust's keygen cannot build (`assert_phase_exists`, `circuit.rs:2420-2431`). `WellFormed` excludes them (`advicePhaseTotal`, `challengePhaseTotal`, `singlePhase`). `Verdict.verify` has no `WellFormed` hypothesis, so the definitions differ on such keys.

The docstring above `scatterIndexed` says a hole "would leave the default point in the transcript". That is wrong: the default is never absorbed.

### F8. UNCLEAR: which build profile is the reference? Overflow is modelled with release semantics

**Lean:**

- `Exec/Verifier.lean:697-711` (`readFixedEvals`): a wrapped `usize` subtraction becomes `unexpectedEof`.
- `:889` (`wrapI32`), and `Exec/Permutation.lean:148-159` (`wrapI32`/`asI32`/`negI32`): i32 wrapping.

**Rust:**

- `verifier.rs:400`: `vk.cs.num_fixed_columns() - vk.cs.num_simple_selectors()`.
- `:348`: `max_instance_len as i32 + min_rotation.abs()`.
- The workspace `Cargo.toml` turns `overflow-checks` off only in `[profile.bench]`.
- The modelled entry point, `test.rs:340-367`, is a `#[test]`, so it builds with overflow checks on and panics where the port wraps.

**Consequence:** in every case checked, both sides reject and only the error differs (a transcript error against a panic). The fix is to state which profile the reference models.

Related: the docstring at `Exec/Domain.lean:93-95` says `1u64 << k` "panics … in both profiles". In release the shift is masked. This is not on the verdict path (F2).

### F9. UNMODELLED: rotations are `Int`, Rust's are `i32`

**Lean:**

- `Exec/Circuit.lean:136-147`: `Rotation.value (v : Int)`, unbounded.
- `Exec/Verifier.lean:914`: `let offset := (maxRot - q.2.int).toNat`.

**Rust:**

- `proofs/src/poly/mod.rs:509`: `pub struct Rotation(pub i32);`.
- `verifier.rs:367`: `let offset = (max_rotation - rotation.0) as usize;` (an i32 subtraction).

**What differs:** only `abs` (`i32Abs`, `Verifier.lean:673`) and the end of the rotation window (`wrapI32`) model i32 arithmetic. Rotations outside the i32 range exist only on the Lean side. With an empty instance column the Lean computes 0, where Rust panics on an out-of-range slice start.

**Consequence:** none for real keys.

### F10. UNMODELLED (representation): the Lean `ConstraintSystem` is wider than Rust's

**Lean:** `Exec/Circuit.lean:1122-1183`. The query arrays are `Array (Column × Rotation)`, with a column type the type system does not constrain. `numAdviceQueries` is a free field.

**Rust:** `circuit.rs:1695-1701` types each array (`Vec<(Column<Fixed>, Rotation)>` and so on). `num_advice_queries` is private and kept in step by `query_advice_index`.

**Consequence:** none on keys Rust builds. A hand-built key can take paths Rust cannot represent; for example `getFixedQueryIndex` misses an advice-typed entry and panics as at `circuit.rs:2084`. `WellFormed` covers this only in part.

### F11. UNMODELLED (no effect on the verdict): four Rust panics are silent fallbacks in the Lean

None of them is reachable on the verdict path.

1. `AccMsm.lookupFixedBase` (`Exec/Accumulator.lean:618-622`) returns `1`. Rust panics at `circuits/src/verifier/msm.rs:153`: `.unwrap_or_else(|| panic!("Base not provided: {key}"))`.
2. `MSMKZG.eval` (`Exec/Kzg/Msm.lean:113-117`) uses `m.bases.getD 0 1`. Rust indexes `self.bases[0]` (`proofs/src/poly/kzg/msm.rs:141-142`). Already documented in the Lean.
3. `MultiPrepare.buildQ` (`Exec/Kzg/MultiOpen.lean:123-125`, `arraySetD`) ignores an out-of-range set index. Rust panics at `kzg/mod.rs:386-387`: `q_coms[com_data.set_index].push(msm)`.
4. `AccMsm.eval` on an `AccMsm` with `bases.size ≠ scalars.size` pairs the fixed scalars with the wrong bases. Rust's `Msm::new` and `from_terms` assert equal lengths (`msm.rs:88`, `:118`). Building the structure literal skips `AccMsm.new`.

### F12. STALE: citations and docstrings; the behaviour is the same

- **a.** `Exec/Verifier.lean:49`: `VerifierTrace` cites `plonk/verifier.rs:26-37`. The struct is at `plonk/traces.rs:34-45`.
- **b.** `Exec/VerifyingKey.lean`:
  - `VerifyingKey.n` cites `plonk/mod.rs:122-124`; it is now `:81-83`.
  - The header cites `:289-291`; that is now `:268-270`.
  - `WellFormed.singlePhase` says the schedule has "no per-phase loop". `parseTrace` now has one (`Verifier.lean:148-167`).
- **c.** `Exec/Features.lean:11-19`: the fields are named after `solidity-verifier` features. The code branches on midnight-proofs features (see F1).
- **d.** `Exec/Trash.lean:152-155` says the trash-challenge powers run "ascending". The text then describes descending powers. The code matches `trash.rs:82-84`.
- **e.** `Exec/Kzg/MultiOpen.lean:54-57` says the two `evalPolynomial` branches are "provably equal". Only a KAT checks it. The behaviour is the same: with `numThreads = 1` the result is the Horner value.
- **f.** `Exec/Permutation.lean:353-359` says the zip-before-lookup order avoids "a panic the reference never reaches". In Rust (`permutation.rs:264-274`) the right-hand loop looks up every column anyway, so only the panic site can differ. The code matches Rust.
- **g.** `Exec/Transcript.lean:71-74`: the docstring of `hashableU32` says it is "reached by the committed-instance count". That count is absorbed as a scalar (`verifier.rs:98`, `Verifier.lean:126`); `u32` is not used on the verifier path.
- **h.** Line citations in the transcript files are off. They now point to:
  - `transcript/mod.rs`: `Hashable` `:56-65`, the struct `:107-112`, `init` `:125-137`, `squeeze_challenge` `:139-141`, `common` `:143-147`, `read` `:149-154`, `assert_empty` `:166-175`, `read_n` `:178-184`.
  - `implementors.rs`: the Fq impls `:315-342`, the G1 impls `:264-313`, the u32 impls `:62-76`.
  - `Exec/Error.lean:23` cites `mod.rs:157`, which is now `:172`.
  - The modelled code is now `test.rs:355-370` (`Native.lean`, `Verdict.lean`): `init_from_bytes` at 355, `prepare` at 356-361, `assert_empty` at 362, verify at 363-365.
- **i.** `Exec/Transcript.lean:305`: the docstring of `transcriptKat_challenge` contains the literal word `undefined` where a sentence was lost.
- **j.** `Exec/Native.lean:4-7`: the "filled in during Phase 2" header (inventory §11.2). Confirmed.
- **k.** `Exec/Kzg/Utils.lean:203-207`: the `computeDummyQueries` docstring says single-point sets are "deliberately left alone". The code pads them, and so does Rust (`utils.rs:142-143`, `:181-187`). The panic citations `:158` and `:166` are now `:160` and `:168`.
- **l.** Other moved citations:
  - In `Exec/Kzg/MultiOpen.lean`, `vCalc` cites `kzg/mod.rs:510-516` (now `:516-527`), and the `π` read is cited at `:527-533` (now `:534`).
  - `Exec/Query.lean:126,134`: the `as_terms` assert is at `query.rs:154`.
  - `AccumulatorVerdict.lean:221-223`: `ivc/verifier.rs:69,125` is now `:70,127`, and `artifacts.rs:164,171` is now `:165,172`.
  - `Exec/Accumulator.lean:741-743`: the sort is at `artifacts.rs:187`.
  - `Exec/Kzg/Params.lean:39`: `read` is at `params.rs:296-307`.

### Known items, confirmed or refuted

- **`-G` fixed base: confirmed.** `Exec/Accumulator.lean:575` has `accMapInsert #[] "-G" ((1 : G₁)⁻¹)`, where Rust has `circuits/src/verifier/mod.rs:119`: `fixed_bases.insert(String::from("-G"), -S::C::generator())`. It does not affect the verdict:
  - only `Exec/Accumulator.lean` uses this table;
  - `accumulatorOk` uses `selfVkFixedBases`, which has `P.g₁⁻¹` (`AccumulatorVerdict.lean:226`);
  - the multi-open's own `-G` is also `P.g₁⁻¹` (`MultiOpen.lean:315`).

  The rest of `fixedBases` and `fixedBaseNames` matches `mod.rs:113-160`. The name order matches Rust's `BTreeMap<String, _>`: `"-G"` sorts before `"self_vk_…"`, and `"…_10"` before `"…_2"`, by bytes in both.
- **Flag words in the point-pair layout: confirmed.** `pointWords` (`Exec/Accumulator.lean:223-224`) always adds a flag word. Rust adds one only for point-and-scalar (`api.rs:120-127`); a point pair is 8 words (`api.rs:91`). So `pointPairWords`, `fixedPayloadWords`, `validFor`, `fixedScalarCount`, `loadAccPoint` and `decodeAcc` are wrong for `.pointPair`. None is on the verdict path: `readAccB` reads 8 words.
- **`alphaOf` includes the key digest: confirmed.** It hashes 0x240 bytes. The contract hashes 0x220: the tag and four points (`proofs/solidity-verifier/src/lowering/layout/mod.rs:160`, asserted at `:719`). This is contract side only.
- **`Features.solidity` hard-codes truncated challenges: confirmed.**
  - `Exec/Features.lean:32` sets it.
  - It agrees with the modelled test, which exists only under `#[cfg(feature = "truncated-challenges")]` (`test.rs:291`).
  - Every truncation site matches Rust: the x1 powers, x3, the collapse `skip(1)` and the x4 powers are truncated; the raw x1, x2 and x4 are not.
  - The deployed value is still `TODO(BASELINE)`; see F1 for the other flag.
- **`verifyNative` fixes Keccak: confirmed.** `Transcript.initFromBytes` takes the default `hash := keccak256` (`Exec/Transcript.lean:94,110-111`). `Reference.verify` takes `H` and is `verifyNative` at Keccak, by `rfl`.

## Review table

The verdict column is `same` or a finding id. "same (Fn)" means the behaviour is the same, with the caveat of Fn.

### Exec/Verifier.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| VerifierTrace | Verifier.lean:53 | plonk/traces.rs:34-45 | F12a | fields and order the same |
| adviceReadOrder | Verifier.lean:72 | verifier.rs:112-126 | same | zip-over-phase order |
| scatterIndexed | Verifier.lean:85 | verifier.rs:108-110,118,134 | F7 | a hole faults; Rust keeps the default |
| parseTrace | Verifier.lean:94 | verifier.rs:24-231 | same (F7) | every read, absorb, squeeze and check, in order; three `InvalidInstances` exits; zip truncation of the column-count check |
| LagrangeTriple / lagrangeTriple | Verifier.lean:237,245 | plonk/mod.rs:509-515 | same | bf+2 entries |
| partiallyEvaluateIdentities | Verifier.lean:284 | plonk/mod.rs:488-608 | same (F3) | gate tagging, and perm/logup/trash order and arguments |
| listInsertAt | Verifier.lean:660 | verifier.rs:410 | same | `Vec::insert` panic kept |
| i32Abs | Verifier.lean:673 | verifier.rs:348 | same | |
| readFixedEvals | Verifier.lean:704 | verifier.rs:395-412 | same (F8) | |
| collectQueries | Verifier.lean:741 | verifier.rs:576-647 | same | slot identity = `ptr::eq` for one proof |
| AlgebraRead | Verifier.lean:823 | (locals) | same | |
| readAlgebra | Verifier.lean:849 | verifier.rs:283-439 | same (F8, F9) | read order and rotation window |
| linearize | Verifier.lean:954 | verifier.rs:475-647 | same | |
| verifyAlgebraicConstraints | Verifier.lean:1026 | verifier.rs:238-652 | same | `map_err(Opening)` maps errors only, panics pass through |
| prepare | Verifier.lean:1084 | verifier.rs:659-697 | same | |

### Exec/Linearization.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| optionNatLt | Linearization.lean:34 | derived `Ord` on `Option<usize>` | same | |
| groupedAdd | Linearization.lean:42 | linearization/verifier.rs:76 | same | sorted assoc list = BTreeMap |
| computeLinearizationCommitment | Linearization.lean:68 | linearization/verifier.rs:45-104 | same | limb scalars from 1-xⁿ, reversed y-powers, panics |

### Exec/Query.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| CommitmentLabel / text | Query.lean:21,39 | poly/query.rs:12-38 | same | |
| CommitSlot | Query.lean:80 | poly/query.rs:113,125 | same | models `ptr::eq`; Verifier, Permutation, LogUp and Trash slots match the Rust allocations for one proof |
| CommitmentReference / beq | Query.lean:102,117 | poly/query.rs:112-133 | same | `Linear` compared by value, labels ignored |
| CommitmentReference.asTerms | Query.lean:128 | poly/query.rs:148-163 | same (F12l) | |
| VerifierQuery / new / newLinear | Query.lean:141-181 | poly/query.rs:166-251 | same | |

### Exec/VerifyingKey.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| VerifyingKey | VerifyingKey.lean:41 | plonk/mod.rs:61-70 | F2 | derived fields are free |
| VerifyingKey.n | VerifyingKey.lean:60 | plonk/mod.rs:81-83 | F12b | |
| VerifyingKey.fromParts | VerifyingKey.lean:65 | plonk/mod.rs:223-280 | F2 | no hashing, no degree |
| VerifyingKey.hashInto | VerifyingKey.lean:79 | plonk/mod.rs:283-290 | same | |
| VerifyingKey.WellFormed | VerifyingKey.lean:133 | (none) | F12b | not a hypothesis of `Verdict.verify` (F7) |

### Exec/Circuit.lean (verifier-path parts)

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| Rotation | Circuit.lean:136-151 | poly/mod.rs:509 | F9 | `Int`, not `i32` |
| Phase / cmp | Circuit.lean:165,177 | circuit.rs:103 | same | |
| Any / Column / cmp | Circuit.lean:239-326 | circuit.rs:34-101,206-267 | same | |
| Selector, FixedQuery, AdviceQuery, InstanceQuery, Challenge | Circuit.lean:338-424 | circuit.rs:463-616 | same | |
| Expression | Circuit.lean:453 | circuit.rs:824-849 | same | |
| Expression.Callbacks / evaluate | Circuit.lean:518,545 | circuit.rs:907-1014 | same | left before right; first-error order |
| Expression.degree | Circuit.lean:561 | circuit.rs:1206-1219 | same | |
| Gate / polynomials, SelectorFlag | Circuit.lean:792-837 | circuit.rs:1619-1657 | same | |
| PermutationArgument.requiredDegree | Circuit.lean:877 | permutation.rs | same | |
| maxDegreeNested / maxDegreeFlat / nextPowerOfTwo / rustChunks | Circuit.lean:896-940 | logup.rs:219-330 | same | |
| nbParallelLookupsPerChunk / degreeBatchedArgument / numChunks / chunkByDegree | Circuit.lean:972-1047 | logup.rs:219-346 | same | division by 0 and `chunks(0)` panics kept |
| TrashArgument.requiredDegree | Circuit.lean:1087 | trash.rs:31-34 | same | |
| ConstraintSystem | Circuit.lean:1122 | circuit.rs:1678-1727 | F10 | |
| hasSimpleSelectorCol / numSimpleSelectors | Circuit.lean:1218,1230 | circuit.rs:1838-1848 | same | |
| get{Advice,Fixed,Instance,Any}QueryIndex | Circuit.lean:1312-1348 | circuit.rs:2067-2109 | same | |
| ConstraintSystem.phases | Circuit.lean:1548 | circuit.rs:2435-2439 | same | |
| ConstraintSystem.degree | Circuit.lean:1568 | circuit.rs:2443-2467 | same | |
| ConstraintSystem.blindingFactors | Circuit.lean:1613 | circuit.rs:2472-2512 | same | |
| queryEvalsAt / Expression.verifierCallbacks | Circuit.lean:1722,1756 | plonk/mod.rs:530-541 | same | |

### Exec/Permutation.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| Committed, CommonEvaluated, SetEvaluated, Evaluated, VerifyingKey | Permutation.lean:91-131 | permutation/verifier.rs:12-24; permutation.rs:95-97,180-184 | same | |
| atIndex | :136 | Vec index | same | panic modelled as a Fault |
| wrapI32 / asI32 / negI32 | :148-159 | permutation/verifier.rs:152 | same (F8) | release wrap |
| numChunksOf / chunkOf | :163-167 | `slice::chunks` | same | |
| readProductCommitments | :186 | permutation/verifier.rs:27-61 | same | cs_degree<2 is excluded by WellFormed |
| VerifyingKey.evaluate | :207 | permutation/verifier.rs:64-90 | same | |
| Committed.evaluate | :224 | permutation/verifier.rs:93-141 | same | 3k-2 reads |
| Evaluated.queries | :265 | permutation/verifier.rs:144-182 | same | `rev().skip(1)` order |
| CommonEvaluated.queries | :302 | permutation/verifier.rs:185-198 | same | zip truncation |
| columnEval | :318 | permutation.rs:244-253,264-273 | same | |
| expressions | :369 | permutation.rs:187-282 | same (F3, F12f) | first, last, cross-set, products; δ ladder; active-row factor |

### Exec/Logup.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| CommittedMultiplicities, Committed, Evals, Evaluated | Logup.lean:60-91 | logup/verifier.rs:29-49; logup.rs:375-380 | same | |
| atIndex / indexQuery / evalCallbacks | :96-136 | logup.rs:416-434 | same | |
| readMultiplicities | :143 | logup/verifier.rs:51-69 | same | |
| CommittedMultiplicities.readCommitment | :157 | logup/verifier.rs:72-110 | same | |
| Committed.evaluate | :172 | logup/verifier.rs:113-168 | same | nb_chunks + 3 reads |
| Evaluated.queries | :196 | logup/verifier.rs:171-211 | same | m, h_i, Z, Z(ωx) |
| swapRemove0 | :221 | logup.rs:443 | same | |
| expressions | :249 | logup.rs:400-482 | same | boundary, helper, accumulator; `invert().unwrap()` panic at :460 kept |

### Exec/Trash.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| Committed, Eval, Evaluated | Trash.lean:54-71 | trash/verifier.rs:10-19; trash.rs:52-55 | same | |
| evalCallbacks | :101 | trash.rs:67-79 | same | |
| readCommitted | :119 | trash/verifier.rs:21-38 | same | |
| Committed.evaluate | :126 | trash/verifier.rs:41-62 | same | |
| Evaluated.queries | :135 | trash/verifier.rs:65-74 | same | |
| expressions | :169 | trash.rs:58-88 | same (F12d) | no active-row factor, as in Rust |

### Exec/Domain.lean, Exec/Arith.lean, Exec/Poly.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| EvaluationDomain | Domain.lean:55 | poly/domain.rs:17-32 | F2 | fields free in the VK |
| EvaluationDomain.new | Domain.lean:119 | poly/domain.rs:37-142 | same (F8) | not called on the verdict path |
| getOmega / getOmegaInv / getQuotientPolyDegree | Domain.lean:203-214 | poly/domain.rs:393-401,476-478 | same | |
| rotateOmega | Domain.lean:226 | poly/domain.rs:410-418 | same | negative branch through `unsigned_abs` |
| lIRange | Domain.lean:245 | poly/domain.rs:448-473 | same | 0 at domain points |
| divCeil | Arith.lean:53 | std `div_ceil` | same | |
| FieldConsts | Arith.lean:64 | ff `PrimeField` consts | F3 | values free |
| powVartime / invert | Arith.lean:79,85 | ff-0.13.1 lib.rs:178-191 | same | |
| batchInvert | Arith.lean:99 | ff-0.13.1 batch.rs:32-53 | same | zeros skipped |
| evaluate / evalPolynomial | Arith.lean:115-150 | utils/arithmetic.rs:53-76 | same (F12e) | |
| computeInnerProduct | Arith.lean:157 | arithmetic.rs:81-91 | same | |
| lagrangeInterpolate (and helpers) | Arith.lean:200-269 | arithmetic.rs:172-238 | same | asserts at :173, :177 |
| truncate / powers / truncatedPowers | Arith.lean:283-307 | arithmetic.rs:247-261 | same | |
| innerProduct / evalsInnerProduct | Arith.lean:320,346 | arithmetic.rs:263-317 | same | panic sites kept |
| SerdeFormat / byteLength | Arith.lean:364-380 | utils/helpers.rs | same | not on the verdict path |
| PolyError | Poly.lean:123 | poly/mod.rs:33-44 | same | erased to `Error::Opening` (verifier.rs:651) |

### Exec/Transcript.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| Hashable | Transcript.lean:38 | transcript/mod.rs:56-65 | same (F12h) | |
| hashableFr | Transcript.lean:55 | implementors.rs:315-335 | same (F6) | little-endian on the wire, absorbed big-endian |
| hashableG1 | Transcript.lean:65 | implementors.rs:264-313 | F5 | 48-byte wire, 128-byte EIP-2537 absorb, 128 zero bytes for the identity |
| hashableU32 | Transcript.lean:75 | implementors.rs:62-76 | F12g | not on the verifier path |
| Transcript | Transcript.lean:86 | mod.rs:107-112 | same | state = bytes since the last squeeze (Keccak absorb is `update`) |
| initFromBytes / initWithHash | Transcript.lean:110,115 | mod.rs:132-137; implementors.rs:191-193 | same | no prefix on the Keccak path |
| common | Transcript.lean:120 | mod.rs:143-147 | same | |
| squeeze / squeezeChallenge | Transcript.lean:127,136 | implementors.rs:199-212,20-41,337-342 | same | digest of a clone; reseeded with the raw digest; big-endian mod r |
| read | Transcript.lean:145 | mod.rs:149-154 | same | decode, then absorb `to_input` of the decoded value |
| assertEmpty | Transcript.lean:159 | mod.rs:166-175 | same | `len == position`, `NotFound` |
| readN, tm* wrappers | Transcript.lean:166-201 | mod.rs:178-184 | same | |
| transcriptKat_* | Transcript.lean:211-336 | (tests) | F12i | |

### Common/

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| frOfDigest | Codec.lean:27 | implementors.rs:20-41 | same | needs `p` = the Fq modulus (Spec/Assumptions/Pairing) |
| frToRepr / frToInputBE | Codec.lean:32,44 | implementors.rs:317-325 | same | |
| frOfRepr? | Codec.lean:38 | fq.rs:507-508,739-741 | F6 | |
| G1Codec / widths / roundtrip laws | Codec.lean:81-113 | g1.rs:369-372,762-772; implementors.rs:284-312 | F5 | |
| byte helpers (`bytesToNat*`, `natToBytes*`, `bytesTake`, `eipPad`, …) | Bytes.lean:33-97 | Cursor `read_exact` | same | |
| keccak256 | Keccak.lean:15 | sha3 `Keccak256` | same | KATs only |
| Fr / AdmissiblePairing | Curve.lean:32,37 | (abstract) | same | |
| Word | Word.lean:3 | (none) | same | |

### Exec/Error.lean, Types.lean, Features.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| IoErrorKind / Error / Fault | Error.lean:21-58 | plonk/error.rs:8-48; mod.rs:172 | same (F12h) | |
| Msg | Types.lean:14 | (none) | same | |
| Features | Features.lean:10 | proofs/Cargo.toml:74-112 | F1, F12c | |
| Features.solidity | Features.lean:30 | solidity-verifier/Cargo.toml:80-82; aggregation/Cargo.toml:55-56 | F1 | truncated = true confirmed |

### Exec/Native.lean, NativeIffMsgs.lean, TranscriptLog*.lean (definitions)

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| VerifierEnv | Native.lean:38 | (environment) | F1, F3, F5 | the `fewerPointSetsRuntime`, `delta`, `field` and `g1` parameters |
| msgWire | Native.lean:164 | implementors.rs:301-303,323-325 | same | |
| prepareWith / prepare | Native.lean:178,213 | verifier.rs:659-697 | same | `[[1]]` = `[identity]`, one proof |
| verifyNativeWith / verifyNative | Native.lean:191,221 | test.rs:355-365 | same (F1, F12h) | init → prepare → assert_empty → `DualMSM::verify`; Keccak fixed |
| decodeRust / prepareMsgs / verifyMsgs | Native.lean:242-287 | (none) | same | Lean-only |
| recorded / Tiled / Pres / LogSized / logDispatch / … | TranscriptLog.lean, TranscriptLogSized.lean | (none) | same | proof-side predicates |
| verifyShape | TranscriptLog.lean:3356 | test.rs:355-365 | same | |
| verifyShape_iff_msgs_hash (statement) | NativeIffMsgs.lean | (none) | same | says what its docstring says |

### Verdict.lean, Accepts.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| Reference.verify | Verdict.lean:74 | test.rs:355-365 | same (F1–F5, F12h) | |
| Reference.readMsgs | Verdict.lean:88 | (none) | same | = `decodeRust` at Keccak |
| Reference.repack | Verdict.lean:107 | builder/repack.rs | not audited | calldata side |
| Reference.AcceptsProof | Verdict.lean:120 | (composition) | same | |
| Reference.Accepts | Accepts.lean:60 | (composition) | same | |

### Exec/Kzg/Params.lean, Msm.lean, Utils.lean, MultiOpen.lean, Exec/Pcs.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| ParamsVerifierKZG | Params.lean:18 | poly/kzg/params.rs:280-284 | F4 | |
| ofParams / read | Params.lean:30,45 | params.rs:313-321,296-307 | same (F12l) | |
| gsmul / msmSpecific | Msm.lean:35,52 | kzg/msm.rs:163-191 | same | zip truncation, zero filter |
| MSMKZG / Wf / addMsm / init / fromMany / fromBase / appendTerm / scale / check | Msm.lean:60-120 | kzg/msm.rs:29-138 | same | |
| MSMKZG.eval | Msm.lean:113 | kzg/msm.rs:140-146 | F11 | |
| MSMKZG.collapse | Msm.lean:132 | kzg/msm.rs:94-106 | same | `debug_assert` not modelled |
| msmInnerProduct | Msm.lean:147 | arithmetic.rs:275-299 | same | |
| DualMSM / init / new / scale / addMsm / split | Msm.lean:171-199 | kzg/msm.rs:194-280 | same | |
| DualMSM.check | Msm.lean:222 | kzg/msm.rs:284-308 | same (F4) | e(L, s_g2)·e(R, n_g2) = 1 |
| DualMSM.verify | Msm.lean:238 | kzg/msm.rs:223-234 | same | → `Error.opening` |
| CommitmentData | Utils.lean:34,44 | kzg/utils.rs:11-30 | same | |
| constructIntermediateSets | Utils.lean:124 | kzg/utils.rs:37-133 | same | point/set order; `DuplicatedQuery` collapsed to Opening |
| computeDummyQueries | Utils.lean:217 | kzg/utils.rs:152-189 | F12k | |
| kzgCommitBeq | MultiOpen.lean:46 | poly/query.rs:117-133 | same | |
| numThreads | MultiOpen.lean:57 | arithmetic.rs:53-76 | F12e | |
| MultiPrepare.addDummies | MultiOpen.lean:66 | kzg/mod.rs:336-355 | same | read errors become Opening either way |
| sortById | MultiOpen.lean:89 | kzg/mod.rs:417-424 | same | |
| buildQ | MultiOpen.lean:99 | kzg/mod.rs:373-424 | same (F11) | truncated x1 powers |
| fEval / collapseSkip1 / finalCom / vCalc | MultiOpen.lean:154-191 | kzg/mod.rs:471-527 | same (F12l) | |
| phaseA | MultiOpen.lean:239 | kzg/mod.rs:331-424 | F1 | order dummies → x1 → x2 is right |
| phaseB | MultiOpen.lean:277 | kzg/mod.rs:447-482 | same | f_com, x3 (truncated), q_evals |
| phaseC | MultiOpen.lean:294 | kzg/mod.rs:484-574 | same | x4, final_com, v, π; right side += [x3·π, v·(-G)] |
| multiPrepare | MultiOpen.lean:334 | kzg/mod.rs:321-574 | same (F1) | |
| Guard / Pcs / kzg / kzgGuard | Pcs.lean:36-86 | poly/commitment.rs:65-93; kzg/msm.rs:223-234 | same | |

### Exec/Accumulator.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| AccumulatorEncodingKind / AccumulatorEncoding / new / pointPair | Accumulator.lean:170-200 | solidity-verifier/src/api.rs:43-112 | same | |
| limbsPerInstance / coordinateWords | :207,212 | api.rs:114-117 | same | |
| pointWords / pointPairWords / fixedPayloadWords / validFor / fixedScalarCount | :223-270 | api.rs:120-200 | known (flag) | wrong for `.pointPair`; right for `.pointAndScalar` |
| biToLimbs / biFromLimbs / encodeAccCoordWords | :335-347 | circuits field/foreign/util.rs:81-106; field_chip.rs:130-139 | same | |
| decodeAccCoord / loadAccPoint / decodeAcc / alphaOf / batchedCheck | :361-439,1033,1097,1119 | contract Yul | not audited | contract side; `alphaOf` digest is known |
| AccMsm | :520 | circuits/src/verifier/msm.rs:49-54 | same | sorted array = BTreeMap; UTF-8 byte order |
| accMapInsert / accMapInsertAdd | :531,545 | msm.rs:172-178; accumulator.rs:106-115 | same | |
| fixedCommitmentName / permCommitmentName | :554,558 | circuits/src/verifier/mod.rs:89-97 | same | |
| fixedBases | :574 | circuits/src/verifier/mod.rs:113-133 | known (-G) | the rest is the same |
| fixedBaseNames | :587 | mod.rs:138-160 | same | |
| AccMsm.new / fromTerms | :598,605 | msm.rs:83-124 | same | |
| AccMsm.lookupFixedBase | :618 | msm.rs:153 | F11 | |
| AccMsm.eval | :631 | msm.rs:149-161 | same (F11) | |
| AccMsm.accumulateWithR / collapse | :643,653 | msm.rs:131-181 | same | |
| AccMsm.asPublicInputPoint / asPublicInput | :674,703 | ecc_chip.rs:226-238; msm.rs:210-221 | same (F5) | |
| KzgAcc / new / fromDualMsm | :736-785 | accumulator.rs:70-133,191-193 | same | |
| KzgAcc.check | :837 | accumulator.rs:138-149 | same | trace twin not ported (known) |
| KzgAcc.trivial / collapse / fullyCollapse | :855-872 | accumulator.rs:182-219 | same | |
| KzgAcc.accumulate | :898 | accumulator.rs:223-239 | ASSUMED (`r`) | the Poseidon sponge is not ported (known, inventory §8c) |
| KzgAcc.asPublicInput / encodeAccInstances | :924,946 | accumulator.rs:252-261 | same | |

### AccumulatorVerdict.lean

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| accCoord / eipBytes / accPoint | :93-113 | field_chip.rs:130-139 (encoder) | same (a specification choice) | Rust has no decoder |
| accWord / accSideA / readAccA | :132-165 | ecc_chip.rs:226-238; msm.rs:210-221; accumulator.rs:252-261; api.rs:202-239 | same | inverse of the encoder on collapsed accumulators |
| pointPairAcc / readAccB | :180,191 | api.rs:59-66 | same | 8 words, no flag |
| selfVkFixedBases / selfVkFixedBaseNames | :225,235 | mod.rs:113-133; aggregation/src/ivc/verifier.rs:70,127 | same (F12l) | -G correct; BTreeMap order correct |
| rustPairingCheck | :243 | kzg/msm.rs:284-308 | same | |
| CollapsedShape / accPointCoordWords / pointPairPublicInput | :255-287 | ecc_chip.rs:226-238 | same | |
| readAcc / accumulatorOk | :308,329 | accumulator.rs:138-149; test.rs:420-423 | same (F4) | a definition, not a port: Rust never decodes |

## Rust on the verifier path with no Lean counterpart

- `VerifyingKey::from_parts`, `read` and `read_from_cs` (`proofs/src/plonk/mod.rs:123-280`):
  - building the domain (`EvaluationDomain::new(cs.degree(), k)`, `:175`);
  - `cs.degree()` as stored;
  - the Blake2b `transcript_repr` over the `Debug` text of the pinned VK and constraint system (`circuit.rs:1730-1806`);
  - `directly_convert_selectors_to_fixed` (a port exists but is not called).

  See F2.
- The value of `F::DELTA` and the other `PrimeField` constants (F3).
- `verifier_params` as the only constructor of the verifier parameters, and the G2 byte decoding in `params.rs:296-307` (F4).
- blst's `from_compressed` (on-curve, torsion-free, canonical encoding) and `blst_scalar_fr_check` (F5, F6).
- The `fewer_point_sets_runtime` thread-local, its default `true` and its `scoped` setter (`kzg/mod.rs:31-106`). Only a Bool, `E.fewerPointSetsRuntime`, stands for it (F1).
- `i32` bounds and overflow behaviour of `Rotation` and of the `usize`/`i32` subtractions under debug overflow checks (F8, F9).
- The Blake2b transcript (`implementors.rs:43-60`, `:133-180`): its keyed init, prefix bytes and `from_uniform_bytes` sampling. Out of scope by design.
- The `dev-curves` BN256 impls.
- `TranscriptInputBytes` and every `#[cfg(feature = "solidity-verifier-trace")]` block in `verifier.rs`, `permutation/verifier.rs`, `logup/verifier.rs`, `trash/verifier.rs`, `kzg/mod.rs`, `kzg/msm.rs` and `accumulator.rs:153-173`. The port follows the build without the feature. The blocks change no transcript byte and no value, but a build with the feature can panic where a build without it goes on: `verifier.rs:450` (`(xn - 1).invert().unwrap()`) runs even when no trace was started, and fails when `x^n = 1`.
- The MSM back ends (`multi_exp`, `msm_best`, the 2^18 threshold) and `G2Prepared` / `multi_miller_loop().final_exponentiation()`. They are abstracted as sums of scalar multiples and by `AdmissiblePairing`.
- `AccumulatorEncoding::validate_for_vk` (`api.rs:202-239`). Its condition is restated in `readAccA`.
- The Poseidon sponge that derives `r` in `verify_final` (`aggregation/src/ivc/verifier.rs:111-151`). Already known.
- The `debug_assert!` on labels in `MSMKZG::collapse` (`msm.rs:95-101`), debug builds only.

## Second pass (2026-12-21)

Same commit, same rules as the first pass: read-only, nothing built, no proof audited. This pass covers the parts of the reference verdict the first pass did not reach: `repack` and the calldata codec, the definitions of `Spec/Exclusions.lean`, the operator and selector-conversion parts of `Exec/Circuit.lean`, `Exec/Kzg/GSMul.lean`, and the tail of `Exec/Accumulator.lean`.

### Coverage (second pass)

**Read in full (definitions):**

- `Verdict.lean` (`verify`, `readMsgs`, `repack`, `AcceptsProof`) and `Accepts.lean:46-66`.
- `Calldata/Codec.lean:1-347`: `WireSlot`, `Msg.slot`, `RepackedProofLayoutPlan.slots`, `msgContractBytes`, `encodeContractProof`, `repackSlot`, `repackProof`, `decodeWire`, `encodeCalldataRaw`, `encodeCalldata`, `repackThenEncode`, `calldataOf`, `cdWord`, `g1WordsOk`, `decodeSlots`, `decodeCalldata`. The rest of the file (theorems and KATs from :348 on) was not audited.
- `Calldata/Layout.lean`, all of it.
- `Exec/Types.lean` (`Msg`), `Exec/Native.lean:164-171` (`msgWire`), `Exec/TranscriptLog.lean:1625-1629` (`logDispatch`), `Exec/Transcript.lean:145-163` (`Transcript.read`, `assertEmpty`), `Exec/Accumulator.lean:472` (`frWord`).
- `Spec/Exclusions.lean`: every `def` (`prepareUpToAlgebra`, `prepareFromAlgebra`, `msgsWire`, `solCommitted`, `solInstances`, `runUpToAlgebra`, `linearizeAt`, `evalChallenge`, `pairingDefect`, `batchedPairingCheck`, `batchPreimage`, `batchAlpha`, `Carries`, `lookupInvertSite`, `LookupZeroDenominator`, `EvalChallengeInDomain`, `PairingCancelsOn`, `AccPairingCancels`, `Excluded`, `ReadKindsDetermined`, `ReadKindsPrefix`, `PrefixRunDetermined`) and the statements, not the proofs, of `prepare_split` and `verify_split`.
- `Exec/Circuit.lean:573-650` (`containsSimpleSelector`, `neg`, `add`, `sub`, `mul`, `scaledMul`), the skip notes at :651-729, and :1260-1265 and :1360-1510 (`queryFixedIndex`, `replaceSelectors`, `replaceSelectorsWithFixed`, `directlyConvertSelectorsToFixed`).
- `Exec/Kzg/GSMul.lean`, all of it: seven theorems, no definition.
- `Exec/Accumulator.lean:1146-2767`: the definitions only. They are `accGenX`, `accGenY` (:1235-1239) and thirteen `…Kats_ok` booleans; everything else in the range is comments, theorems and KATs.
- `AccumulatorVerdict.lean`: the definitions, to trace what `accumulatorOk` unfolds to (item 4).

**Rust read for the comparison:**

- `proofs/solidity-verifier/src/builder/repack.rs` (a delegation wrapper), `src/lowering/calldata.rs` (all), `src/evm.rs:14-39`, `src/lowering/quotient_numerator/vm/mod.rs:155-221` and `:934-940`, `src/lowering/abi/proof.rs:271-292`, `src/lowering/layout/mod.rs:17-54`, `:140-160` and `:192-203`, `src/lowering/encoding/mod.rs:885-904`, `src/api.rs:503-526`, `src/lowering/vk.rs:305-353`, and the call sites of `encode_calldata` / `repack_proof` in `tests/*.rs`.
- `proofs/src/transcript/implementors.rs:264-313`; `curves/src/bls12_381/g1.rs:338-415` and `:755-806`; `curves/src/bls12_381/fp.rs:644-656`.
- `proofs/src/plonk/verifier.rs:40-105` and `:236-651`; `plonk/logup.rs:436-470`; `plonk/linearization/verifier.rs:70-104`; `plonk/mod.rs:180-190` and `:505-516`; `poly/kzg/mod.rs:470-482`.
- `proofs/src/plonk/circuit.rs:1240-1462`, `:2009-2022`, `:2158-2265` and `:2318-2330`.
- Templates: `FinalPairing.yul:1-80`, `VkLoading.yul:82-112` (the instance-count lines), `Lagrange.yul:15-34, 89`, `AssemblyHelpers.yul:6-21` (`scalar_inv`), `AccumulatorHelpers.yul:160-300` (sampled), and the PCS emitter in `src/lowering/kzg/mod.rs:1340-1475`.

**Sampled:** `AccumulatorHelpers.yul` (how `ACC_LHS_MPTR` / `ACC_RHS_MPTR` are filled; only to check what bytes `batchPreimage` stands for).

**Not reached:**

- `Calldata/Codec.lean:348-3487`: theorems and KATs.
- `Exec/Circuit.lean:1800-2201` (KATs) and the rest of `Exec/Native.lean:52-160` (comment block).
- `generator`-side layout construction (`ProofCalldataLayout::from_protocol`, `kzg::num_point_sets`, `kzg::num_dummy_queries`). The plan counts are compared with the verifier only structurally (G2), not computed.
- The blst C sources: `blst_lendian_from_fp`, `blst_p1_uncompress`. (`blst_p1_affine_serialize` was read later; see "Settled after the audit", G3.)
- `Theory/`, and every proof.

### Which Rust function `repack` models

There are two Rust conversion programs at this commit, and `Reference.repack` (`Verdict.lean:110-113`) is a port of neither. It reads the messages from the verifier's own transcript log and encodes each one; the Rust walks a fixed layout plan built by the generator.

1. **`VerifierBuildInputs::encode_calldata`** (`proofs/solidity-verifier/src/lowering/calldata.rs:116-133`), reached through `SolidityGenerator::encode_calldata` (`builder/repack.rs:13-19`). It checks `instances.len() == self.num_instances` (`:121`), then calls `repack_proof` (`:42-113`), then `evm::encode_calldata` (`evm.rs:22-39`). The fixture tests use it.
2. **`repack_proof` followed by the public `evm::encode_calldata`**, with no instance-count check. `tests/ivc_keccak_solidity.rs:1303-1311` uses this one.

**Element by element, on inputs the verifier accepts, they agree with the Lean.**

- **Selector and head:** `1e8e1e13`, then `0x40`, then `0x60 + |proof|`, then `|proof|` (`evm.rs:15, 27-33`; `Layout.lean:419, 431-447`).
- **G1 point:** both use the decoder the verifier uses, `from_compressed` (on curve and torsion-free, `g1.rs:369-372`, `:778-780`), so on an accepted proof every point decodes.
  - The identity becomes `0^128` (`calldata.rs:73-75`).
  - Any other point becomes `0^16 ‖ x_be(48) ‖ 0^16 ‖ y_be(48)` (`:77-84`). The Lean writes `toEip` (`Codec.lean:132-134`), whose shape is pinned by `G1CodecLaws` (F5; G3 below).
- **Scalar:** Rust reverses the 32 raw bytes with no canonicity check (`vm/mod.rs:934-940`). The Lean writes `natToBytesBE s.val 32` of the decoded scalar (`frToInputBE`). These are the same bytes whenever the raw bytes are canonical, and on an accepted proof they always are, since the verifier read them with `from_repr`.
- **Public inputs:** `fe_to_u256` (`encoding/mod.rs:885-896`) and `frWord` both give the canonical value as a big-endian word.
- **Trailing or missing bytes:** Rust returns `LengthMismatch` (`calldata.rs:48-56`). The Lean `readMsgs` returns `none` when bytes are left over or a read fails (`Verdict.lean:96`). On the `Accepts` domain neither case arises, because `verify` requires `assertEmpty`.
- **Errors and panics:** Rust can return `LengthMismatch`, `InvalidCompressedG1`, or `GeneratorError::Planning` (the instance count). It has no reachable panic: after the length guard, the slices `compressed[cursor..cursor+48]` and `[..+32]` are in range, and `debug_assert_eq!(cursor, compressed.len())` holds whenever the length guard passed.

**Exact statement.** Take `(π, inst)` with `verify … inst π = .ok ()`. Then `repack … inst π = some cd_L`, where `cd_L = evm::encode_calldata(conv(reads(π)), inst)` and `conv` converts each message the verifier read. Rust program 2 returns `cd_L` exactly when the kinds of the verifier's reads, in order, are `plan.slots` (G2). Rust program 1 returns `cd_L` exactly when, in addition, `inst.len() = num_instances` (G1). Otherwise Rust returns an error, or, when two schedules have the same total width, possibly other bytes. So the correspondence is exact only under two side conditions that `Accepts` does not state.

### Findings (second pass)

#### G1. UNMODELLED: the public-input count. `Accepts` admits calldata with any number of instances

**Lean:**

- `Verdict.lean:110-113`: `repack` encodes `inst.toList.map frWord` for any `inst`.
- `Accepts.lean:60-66`: `Accepts` quantifies over `inst : Array (Fr p)` with no size condition. Nothing in `verify` bounds `inst.size` from below.
- With `acc = none`, `accumulatorOk` is `True` (`AccumulatorVerdict.lean:333`), so nothing else constrains it either.

**Rust:**

- `proofs/solidity-verifier/src/lowering/calldata.rs:121`:

  ```rust
  if instances.len() != self.num_instances {
  ```

  It returns `GeneratorError::Planning { stage: "calldata", … }`.
- The contract checks the same count. `VkLoading.yul:103`:

  ```
  success := and(success, eq({{ num_instances }}, calldataload(NUM_INSTANCE_CPTR)))
  ```

  `:109` also pins `calldatasize`.
- The native verifier does not fix the length. It absorbs `instance.len()` and the values (`proofs/src/plonk/verifier.rs:94-101`), and the instance evaluation works for any length that fits the `l_i_range` window (`:337-366`).
- The Lean's own contract-side decoder has the guard as well (`Calldata/Codec.lean:340`), but `Accepts` does not use it.

**Input:**

- A key whose generator config has `num_instances = 2`, with no accumulator.
- A native proof created and verified for `inst = [a]`, a single instance value. Rust's prover and `prepare` both accept it.
- Then `Accepts … none cd` holds for `cd = calldataOf E.g1 ms [frWord a]`, whose instance-count word is 1.
- Rust's `encode_calldata` refuses this input, and the contract reverts at `VkLoading.yul:103`.

**Consequence:**

- With this `Accepts`, the direction "Rust accepts → the contract accepts" of the headline theorem is false for every no-accumulator configuration with `num_instances ≥ 1`.
- With an accumulator configured, `readAccA` and `readAccB` tie `inst.size` to `offset + 12 (+ tail)` or `offset + 8`. That is the generator's `num_instances` only if the config satisfies it exactly, and `validate_for_vk` only bounds it (`api.rs:202-239`).
- `LookupZeroDenominator` has the same freedom in its `inst`. There it only over-excludes calls the contract rejects anyway.
- **Fix:** add `inst.size = I.config.numInstances` to `Accepts`, and so to `Carries` and the three events. Equivalently, model program 1, not program 2.

#### G2. ASSUMED (known obligation, made precise): the verifier's read schedule equals the generator's plan

**Lean:** `repack` takes its schedule from the transcript log (`Verdict.lean:100-103`, `logDispatch` at `Exec/TranscriptLog.lean:1625-1629`). There is no plan anywhere in `Accepts`.

**Rust:** `repack_proof` takes its schedule from the plan: G1 × `prefix_g1_count`, then Fr × `num_evals`, then G1, then Fr × `num_point_sets`, then G1 (`calldata.rs:93-110`; `vm/mod.rs:164-221`). The plan is built from `ProofCalldataLayout` (`abi/proof.rs:271-292`).

**What differs:**

- The two coincide exactly when the verifier reads, in order, `prefix_g1_count` points, `num_evals` scalars, one point, `num_point_sets` scalars and one point. Only the counts matter, not the grouping, since each message is encoded on its own.
- SPEC §2.3 records this as an open obligation for the algebra theorem; the `ReadKinds*` hypotheses of `Exclusions.lean` are its prefix forms. This pass confirms that nothing else is needed for the bytes to agree.
- One concrete way the two can come apart, which the obligation must cover:
  - The generator adds dummy evaluations only under the solidity-verifier feature `outer-fewer-point-sets`: `src/lowering/vk.rs:337`, `let n_dummy = if cfg!(feature = "outer-fewer-point-sets") {`.
  - The native verifier reads them under midnight-proofs `fewer-point-sets` and the runtime switch (F1).
  - Under the profile `evm,truncated-challenges,in-circuit-fewer-point-sets`, with the switch at its default, a proof of a circuit with non-empty dummy queries is accepted by native Rust. On that proof `repack_proof` returns `LengthMismatch`. The Lean, with `outerFewerPointSets = false`, reads no dummies and agrees with the plan, so the disagreement is F1's, not `repack`'s.
- `num_point_sets` is computed by the generator (`kzg::num_point_sets`) independently of the verifier's `construct_intermediate_sets`. Their agreement was not checked here.

**Consequence:** the reference verdict is the Rust conversion only on keys and features where the schedule equality holds. It must be proved, as planned, or stated.

#### G3. ASSUMED (extends F5): one codec field `toEip` stands for two different Rust encoders

**Lean:** `msgContractBytes` (`Codec.lean:133`) and the transcript absorb (`hashableG1`, `Exec/Transcript.lean:65-69`) both use `E.g1.toEip`.

**Rust:**

- The transcript absorbs `to_input` (`implementors.rs:284-298`). That is `blst_p1_affine_serialize` (`g1.rs:340-345`), with its 96 bytes copied into `out[16..64]` and `out[80..128]`.
- The repacker writes `pt.x().to_bytes_be()` and `pt.y().to_bytes_be()` (`calldata.rs:77-84`). That is `blst_lendian_from_fp` reversed (`fp.rs:644-656`).

**What differs:** they are the same bytes if and only if `blst_p1_affine_serialize` writes `x_be ‖ y_be` with all three flag bits clear for a non-infinity point. That is the documented blst behaviour, and the Rust comment at `implementors.rs:289-292` assumes it, but the blst source is not in the tree. On the identity, both give `0^128` (`implementors.rs:287`, `calldata.rs:73-75`).

**Consequence:** if they differed, the contract would absorb the repacked bytes while Rust absorbed others, and every challenge would differ. Pinning `E.g1.toEip` to one of them (F5) leaves the other unproved. The conformance replay agrees on real points.

#### G4. WRONG (off the verdict path): the port's `repackProof` rejects non-canonical scalars; Rust at this commit does not

**Lean:**

- `Calldata/Codec.lean:165-173` (`repackSlot`, `.fr` arm):

  ```lean
  match Midfall.frOfRepr? (p := p) le with
  | none => .error (RepackError.nonCanonicalScalar …
  ```

- `Calldata/Layout.lean:350-362` gives `RepackError` a third variant, `nonCanonicalScalar`. `decodeWire` (`Codec.lean:216-219`) has the same check.

**Rust:**

- `api.rs:505-526`: `enum RepackError` has only `LengthMismatch` and `InvalidCompressedG1`.
- `calldata.rs:87-92`: `push_scalar_be` calls `scalar_le_to_be_word`, which only reverses (`vm/mod.rs:934-940`).

**Input:** a native proof of the right length whose first evaluation scalar is `r` in little-endian. Rust repacks it, writing the word `r` big-endian. The Lean `repackProof` returns `.error nonCanonicalScalar`.

**Consequence:** none for the verdict. `repackProof`, `decodeWire`, `encodeCalldata` and `repackThenEncode` are not used by `Verdict.lean`, `Accepts.lean`, `AccumulatorVerdict.lean` or `Spec/Exclusions.lean` (checked by search), and on proofs the verifier accepts the scalar is canonical anyway. They are ports of the older generator (`formal/baseline` 7730c420) and should not be cited as ports of this commit.

#### G5. STALE: citations, and dead constants

- **a.** `Verdict.lean:17` and `:53` name `builder/repack.rs` as the conversion. That file holds two delegating methods. The code is `lowering/calldata.rs:42-133` and `evm.rs:22-39`, and there are two programs, not one (see above).
- **b.** `Calldata/Codec.lean` cites line numbers that have moved:
  - `calldata.rs:43-128` is now `:42-113`;
  - `CD:132-149` and `CD:137-146` are now `:116-133` and `:121-130`;
  - `CD:61-87` (`push_g1`) is now `:60-86`, and `CD:88-108` (`push_scalar_be`) is now `:87-92`;
  - `CD:109-126` (the walk) is now `:93-110`;
  - `API:531-560` (`RepackError`) is now `api.rs:505-526`;
  - `CD:102` (a second `hex::encode`) no longer exists.
- **c.** `Calldata/Layout.lean`: the `QVM:167-210` citations are now `vm/mod.rs:164-221`. `QVM:942` is now `:934-940`. Each of these docstrings is tagged `@formal-baseline`, so this is expected, but it is not this commit.
- **d.** `Exec/Accumulator.lean:132-154` describes an older frame:
  - `accPairingBatchVkDigestOffset`, and the RHS/LHS/ACC offsets at `2·word + k·G1`;
  - `accPairingBatchHashBytes = 0x240`;
  - citations `layout/mod.rs:330-348`.

  The current frame has no digest slot: the offsets are `word + k·G1` and the frame is `0x220` bytes (`layout/mod.rs:151-160`). The tag value is still right; it is at `:149-150`. These constants are dead for the verdict (see item 4), and the known `alphaOf` finding is the same staleness.
- **e.** `Spec/Exclusions.lean`: every cited line was checked and is current:
  - `verifier.rs:263`, `:304`, `:326-327`, `:450`, `:649-651`;
  - `logup.rs:458-461` (the `invert().unwrap()` is at `:460`);
  - `Exec/Logup.lean:281`;
  - `layout/mod.rs:149-160`;
  - `FinalPairing.yul:16-28`, `:65-79`.

  Nothing stale there.

### Item 2: `Spec/Exclusions.lean` against the Rust and the templates

- **Split point: right.**
  - `prepareUpToAlgebra` (`Exclusions.lean:135-146`) is `parseTrace`, then the `committed.isEmpty` check (`verifier.rs:263-265`), then `readAlgebra`.
  - `readAlgebra` covers `:283-439`: the quotient-limb reads, `x` at `:304`, `xn` at `:326-327`, the instance evaluations (including the `l_i_range` window and the slice panics at `:366`/`:370`), and the advice, fixed, permutation, lookup and trash evaluation reads ending at `:431-439`.
  - `prepareFromAlgebra` (`:155-172`) starts where Rust's `partially_evaluate_identities` call starts (`:477`). Between `:439` and `:477` there is only the `#[cfg(feature = "solidity-verifier-trace")]` block.
  - Rust reads nothing from the transcript after `x` except evaluations, until `multi_prepare` (`:651`). So `alg.x` is the squeezed `x`, and `prepare_split` makes the cut the port's own.
- **The lookup inversion is the only panic in `linearize` that depends on the proof: confirmed.**
  - Rust has three `invert().unwrap()` on the verifier path:
    - `logup.rs:460`, inside `partially_evaluate_identities`;
    - `verifier.rs:311` and `:450`, both inside `solidity-verifier-trace` blocks;
    - `poly/kzg/mod.rs:479`, inside `multi_prepare`, after `linearize`.
  - The other panics reachable from `linearize` depend only on the key:
    - the slice and `unwrap` indexes in `plonk/mod.rs:511-535`;
    - `linearization/verifier.rs:84` (`vk.fixed_commitments[col_idx]`);
    - `trash.rs:70-73`;
    - the permutation indexes.

    They fire on every proof or on none.
  - The Lean raises the string `"proofs/src/plonk/logup.rs:460"` at one place (`Exec/Logup.lean:281`), inside the same zip-truncated chunk loop. The loop runs in the same order: every compressed input plus β is computed first, then the product, then the partial products, and the first zero panics. `lookupInvertSite` (`Exclusions.lean:652`) is that string.
- **`kzg/mod.rs:479` is not an exclusion, and rightly so.** When `x3` equals a point of some set, Rust panics. The contract reverts in `scalar_inv(0)` (`AssemblyHelpers.yul:9`, used by every per-set denominator in `src/lowering/kzg/mod.rs:1365-1455`). Both reject.
- **`batchPreimage` matches the template.**
  - `FinalPairing.yul:19` stores the tag word with `mstore`. The tag is a 29-byte literal (`layout/mod.rs:149-150`), so the word is `00·3 ‖ "pairing-batch-acc-kzg" ‖ 00·8`, which is `wordToBytesBE accPairingBatchDomainTag`. The comment in the Rust ("right-padded to one EVM word") is wrong about the value; the Lean docstring is right.
  - Next come `PAIRING_RHS_MPTR` at `+0x20`, `PAIRING_LHS_MPTR` at `+0xa0`, `ACC_RHS_MPTR` at `+0x120` and `ACC_LHS_MPTR` at `+0x1a0` (`:20-23`; offsets at `layout/mod.rs:152-158`). That is right before left on both pairs, as in `batchPreimage`.
  - The frame is `0x220` bytes (`:160`).
  - Then `mod(keccak256(...), r)` (`:27`), the digest read as a big-endian word as `frOfDigest` does, and zero replaced by one (`:28`). This is `batchAlpha`.
  - What the definition takes on trust, stated in its docstring: that the bytes in those four memory slots are `toEip` of the group elements named. The KZG slots hold precompile outputs. The accumulator slots hold four zero words for a flagged identity (`AccumulatorHelpers.yul:176-186`), and otherwise the rebuilt EIP-2537 words or a G1MSM output (`:293-300`).
- **`batchedPairingCheck` matches.** It is `e(K_L + αA_L, s_g2)·e(K_R + αA_R, n_g2) = 1`. With `n_g2 = -[1]₂` that is `FinalPairing.yul:9-10, 79`, with both sides negated.
- **`EvalChallengeInDomain`, `PairingCancelsOn`, `Carries`: same, subject to G1.** Each carries `inst` with no count condition.

### Item 3: `Exec/Circuit.lean`, operators and selector conversion

- **The operators.**
  - `Expression.neg`, `add`, `sub`, `mul` and `scaledMul` (`Circuit.lean:596-649`) match `circuit.rs:1322-1462` in every respect: the guard (`||` for add and sub, `&&` for mul), the panic before the short-circuits, the short-circuit order (zero, then left one, then right one for mul), `0 - b = Negated(b)`, and `a * f` with no checks.
  - `containsSimpleSelector` (`:579-591`) matches `circuit.rs:1243-1257`; `product` is `||`.
  - `ConstraintSystem.queryFixedIndex` (`:1260-1265`) matches `circuit.rs:2009-2022`.
- **The selector conversion.**
  - `replaceSelectors` (`:1380-1413`) matches the nested `replace_selectors` (`circuit.rs:2206-2229`). The `assert!` comes before the index. The first fault in left-to-right, children-first order is Rust's first panic, because the `Except` callbacks keep the left error over the right, and both over the operator's own panic.
  - `replaceSelectorsWithFixed` (`:1424-1446`) keeps Rust's four passes, their order and their `must_be_nonsimple` flags (`:2232-2264`).
  - `directlyConvertSelectorsToFixed` (`:1469-1510`) keeps the assert at `:2166`. It reads `nr_fixed_columns` before the loop. Within each step the order is: allocate the column, then index the flag, then query the index. It shifts every queried selector by the pre-loop count.
- **Reachability.** None of these is on the verdict path. Rust reaches `directly_convert_selectors_to_fixed` only in `VerifyingKey::read_from_cs` (`plonk/mod.rs:187-188`), and the Lean takes the converted `ConstraintSystem` as given (F2). No definition outside `Circuit.lean` and its KATs calls them (checked by search).

### Item 4: GSMul, the tail of Accumulator.lean, and which Accumulator definitions the verdict uses

- **`Exec/Kzg/GSMul.lean`:** seven theorems about `gsmul` (`gsmul_zero`, `_one`, `_one_pt`, `_mul`, `_add`, `_mul_gsmul`, `_nat`) and no definition. There is nothing to compare with Rust.
- **`Exec/Accumulator.lean:1146-2767`:** the only definitions are `accGenX`, `accGenY` (the EIP-2537 G1 generator, KAT data) and the `…Kats_ok` booleans. None is used outside the file.

**Used by the verdict.** These are definitions from `Exec/Accumulator.lean` that the definitions of `Verdict.lean`, `Accepts.lean`, `AccumulatorVerdict.lean` or `Spec/Exclusions.lean` unfold to:

- `frWord` (`repack`, `Carries`, the events).
- `AccumulatorEncoding` and `AccumulatorEncodingKind`; only `offset` and `kind` are read by `readAcc`.
- `accFpModulus` (`accCoord`).
- `AccMsm`, `AccMsm.eval` and `AccMsm.lookupFixedBase` (through `KzgAcc.check` and `PairingCancelsOn`).
- `KzgAcc` and `KzgAcc.check`.
- `accMapInsert`, `fixedCommitmentName` and `permCommitmentName` (`selfVkFixedBases`).
- `accPairingBatchDomainTag` (`batchPreimage`).
- Through `KzgAcc.check`: `msmSpecific`, `MSMKZG.fromBase`, `DualMSM.new` and `DualMSM.check` (Msm.lean, pass 1).

**Used only by theorems** (not by any definition of the four files):

- `encodeAccCoordWords` and `coordOfEip` (`accPointCoordWords`, `pointPairPublicInput`, which no verdict definition uses);
- `checkAccCoordPacking`, `loadAccCoordShifted`, `decodeAccCoord`, `accFpHi`, `accFpMinusOneLo`;
- `limbShapeOk`, `limbsPerInstance`, `coordinateWords`, `accLimbs`, `accLimbBits`;
- `asPublicInputPoint` and `encodeAccInstances` / `KzgAcc.asPublicInput`.

**Dead for the verdict** (no use in the four files at all):

- The contract-side models `loadAccPoint`, `decodeAcc`, `alphaOf`, `batchedCheck` and `isBlsPMinusOne`; `alphaOf` is only named in two docstrings as stale.
- `fixedBases` and `fixedBaseNames`, superseded by `selfVkFixedBases`.
- `pointWords`, `pointPairWords`, `hasCarriedScalars`, `fixedPayloadWords`, `validFor`, `fullyCollapsedPublicInputWords`, `fixedScalarCount`, `biToLimbs` and `biFromLimbs`.
- `AccMsm.new`, `fromTerms`, `accumulateWithR` and `collapse`; `accMapInsertAdd`.
- `KzgAcc.new`, `fromDualMsm`, `trivial`, `collapse`, `fullyCollapse` and `accumulate`; `AccFixedBase`.
- `accLimbsPerWord`, `accIdentityFlagWords`, `accCarriedScalars`, `accWordBytes`, `accG1Bytes`, and the six `accPairingBatch…Offset` / `…HashBytes` constants (G5d).
- `accGenX`, `accGenY` and every KAT.

### Review table (second pass)

| Lean name | file:line | Rust file:line | verdict | note |
|---|---|---|---|---|
| Msg | Exec/Types.lean:14 | (none) | same | |
| Reference.readMsgs | Verdict.lean:91 | verifier reads (verifier.rs) | same | `none` on a failed run or trailing bytes |
| Reference.repack | Verdict.lean:110 | lowering/calldata.rs:116-133, :42-113; evm.rs:22-39 | G1, G2 | no instance-count check; schedule from the log, not the plan |
| Reference.Accepts | Accepts.lean:60 | (composition) | G1 | `inst` unconstrained in size |
| logDispatch | TranscriptLog.lean:1625 | implementors.rs:305-312, 327-334 | same | |
| msgWire | Native.lean:164 | implementors.rs:300-302, 323-325 | same | |
| WireSlot / Msg.slot | Codec.lean:78,89 | calldata.rs:60-92 | same | |
| RepackedProofLayoutPlan.slots | Codec.lean:114 | calldata.rs:93-110 | same | |
| msgContractBytes | Codec.lean:132 | calldata.rs:73-84; vm/mod.rs:934-940 | same (G3) | equal to Rust on canonical scalars |
| encodeContractProof | Codec.lean:139 | calldata.rs:93-112 | same (G2) | |
| repackSlot / repackProof / decodeWire | Codec.lean:155,186,205 | calldata.rs:42-113 | G4, G5b | extra non-canonical-scalar error; off the verdict path |
| encodeCalldataRaw | Codec.lean:230 | evm.rs:22-39 | same | |
| Lowering.encodeCalldata / repackThenEncode | Codec.lean:241,257 | calldata.rs:116-133 | G4, G5b | has the count check `repack` lacks; off the verdict path |
| calldataOf | Codec.lean:270 | evm.rs:22-39 ∘ calldata.rs:93-110 | same (G2) | |
| cdWord / g1WordsOk / decodeSlots / decodeCalldata | Codec.lean:279-346 | contract Yul | not compared | contract side; `:340` is the instance-count guard of G1 |
| wordBytes … abiVerifyProofProofCptr | Layout.lean:32-89 | layout/mod.rs:17-54, 192-201 | same | |
| ProofCalldataLayout.commitmentReadGroups | Layout.lean:282 | abi/proof.rs:271-292 | same | |
| RepackedProofLayoutPlan / fromProofLayout / prefixG1Count / compressedLen / repackedLen | Layout.lean:294-347 | vm/mod.rs:164-207 | same (G5c) | |
| RepackError | Layout.lean:350 | api.rs:505-526 | G4 | extra variant |
| GeneratorError / fromRepackError | Layout.lean:371,409 | api.rs | not compared | off the verdict path |
| fnSigVerifyProof / Generator.encodeCalldata | Layout.lean:419,431 | evm.rs:15, 22-39 | same | |
| frWord | Accumulator.lean:472 | encoding/mod.rs:885-896 | same | |
| prepareUpToAlgebra | Exclusions.lean:135 | verifier.rs:238-439 | same | split point right |
| prepareFromAlgebra | Exclusions.lean:155 | verifier.rs:475-651 | same | `Opening` collapse of multi_prepare errors only |
| msgsWire / solCommitted / solInstances | Exclusions.lean:208-220 | test.rs:355-367 | same | |
| runUpToAlgebra / linearizeAt / evalChallenge | Exclusions.lean:226,235,284 | verifier.rs:304, 475-647 | same | |
| pairingDefect / batchedPairingCheck | Exclusions.lean:418,440 | kzg/msm.rs:284-308; FinalPairing.yul:9-10, 79 | same | |
| batchPreimage / batchAlpha | Exclusions.lean:578,585 | FinalPairing.yul:16-28; layout/mod.rs:149-160 | same | tag left-padded; RHS before LHS; `0x220`; zero → one |
| Carries | Exclusions.lean:622 | (composition) | G1 | |
| lookupInvertSite / LookupZeroDenominator | Exclusions.lean:652,686 | logup.rs:458-461 | same (G1) | the only proof-dependent panic in linearize |
| EvalChallengeInDomain / PairingCancelsOn / AccPairingCancels / Excluded | Exclusions.lean:720-799 | domain.rs:448-473; Lagrange.yul:34, 89; accumulator.rs:139-149 | same (G1) | |
| ReadKindsDetermined / ReadKindsPrefix / PrefixRunDetermined | Exclusions.lean:1138-1170 | (none) | PROVED | in `Proofs/Algebra/Schedule/`: `Facts.lean`, `Replay.lean` |
| Expression.containsSimpleSelector | Circuit.lean:579 | circuit.rs:1243-1257 | same | |
| Expression.neg / add / sub / mul / scaledMul | Circuit.lean:596-649 | circuit.rs:1322-1462 | same | not on the verdict path |
| ConstraintSystem.queryFixedIndex | Circuit.lean:1260 | circuit.rs:2009-2022 | same | |
| replaceSelectors / replaceSelectorsWithFixed | Circuit.lean:1380,1424 | circuit.rs:2204-2265 | same | not on the verdict path (F2) |
| directlyConvertSelectorsToFixed | Circuit.lean:1469 | circuit.rs:2160-2202 | same | not on the verdict path (F2) |
| gsmul_* (7 theorems) | GSMul.lean:43-80 | (none) | n/a | no definitions |
| accGenX / accGenY / *Kats_ok | Accumulator.lean:1235-2056 | (EIP-2537 constants) | n/a | KAT data only |
| accPairingBatch…Offset / …HashBytes | Accumulator.lean:143-154 | layout/mod.rs:151-160 | G5d | stale frame with a digest slot; dead |

## Settled after the audit (2026-12-21, by the coordinator)

- **F6, the scalar check.** blst's `blst_scalar_fr_check` is
  `check_mod_256(a, BLS12_381_r) | bytes_are_zero(a, 32)`, and the portable `check_mod_n`
  returns 1 exactly for a non-zero value below the modulus. So the check accepts exactly the
  values below `r`, zero included, and the port's `frOfRepr?` agrees. Read in blst's public
  source (`src/exports.c`, `src/no_asm.h`, `src/vect.h`, master branch). The second audit
  (2026-12-22) read both assembly variants and the constant `BLS12_381_r` in the vendored blst
  0.3.17, with the same result.
- **G3, one encoder for two Rust functions.** Rust's `to_input` for a G1 point writes 128 zero
  bytes for the identity and otherwise copies the two 48-byte halves of
  `blst_p1_affine_serialize` behind 16 zero bytes each (`proofs/src/transcript/implementors.rs`,
  `to_input`). The repacker writes 128 zero bytes for the identity and otherwise
  `x().to_bytes_be()` and `y().to_bytes_be()` behind 16 zero bytes each
  (`lowering/calldata.rs:73-85`). These agree provided blst's uncompressed serialisation of a
  non-identity point is `x ‖ y` big-endian with no flag bit, which is the standard format. Both
  Rust functions were read. The second audit (2026-12-22) read blst's serialiser in the vendored
  0.3.17 (`src/e1.c:139-162`): `x ‖ y`, big-endian, no flag bit for a non-identity point.
- **G1, the count of public inputs.** Accepted. `Reference.Accepts`, `Carries` and the three
  events take the count; see SPEC.md §2.3 and PLAN.md §3, decision 29.
- **F1, the dummy-query switch.** Accepted; see SPEC.md §2.3 and PLAN.md §3, decision 22. The
  Nightfall build enables `truncated-challenges` and `keccak-transcript` only.
- **F1, F7, F11, F12, G4, G5: corrected in the port on 2026-12-21.** Verified by the
  coordinator: build from deleted outputs (3,875 jobs, 51 s), the headline theorems on the three
  standard axioms, both conformance replays agreeing, and the changed definitions read against
  the Rust (`scatterIndexed` against `plonk/verifier.rs:104-130`; the accumulator sum's two
  panics against `circuits/src/verifier/msm.rs:149-160` and `curves/src/msm.rs:459-460`; the
  dummy-query gate against `poly/kzg/mod.rs:77-87`, `:331-334`). What changed in the verdict
  is in PLAN.md §3, decision 41. One audit citation was itself wrong at the pin: the test
  cited as `test.rs:355-370` is at `:362-374`.
- **Removed from the tree on 2026-12-21** (PLAN.md §3, decision 45): `Theory/Relation.lean`,
  `Theory/Degrees.lean` and `Exec/Poly.lean`. None was on the path to a statement.
  - `Theory/Relation.lean` had a hypothesis of the circuit relation,
    `CommittedInstanceZero`, defined as `True`, under a docstring saying that the committed
    instance column's commitment is the identity. A soundness statement built on it would
    have assumed nothing where the comment claimed an assumption.
  - What `Exec/Poly.lean` recorded, kept here: `proofs/src/poly/mod.rs` is the prover's
    polynomial layer. No verifier-reachable function holds a `Polynomial`; of its 526 lines
    only `enum Error` (33-44) and `Rotation` (505-526) are reachable, and `Rotation` is
    ported in `Exec/Circuit.lean` and `Exec/Domain.lean`. Every `poly::Error` that
    `multi_prepare` returns is replaced by `plonk::Error::Opening` at
    `plonk/verifier.rs:651`, which is the fault the port returns there.
- **Observations of the documentation pass (2026-12-21), none on a statement's path to a
  wrong verdict.** Hypotheses that the proof does not use, all already named with a leading
  underscore: `verifyShape_refutesFailedCheck` (`_hempty`), `natToBytesBE_48_eq` (`_hz`),
  `PresSized.read` and `PresSized.readN` (`_hh`, the allowed-width hypothesis),
  `ofLowDigits_lt_pow` (`_hb`, in two files), `modPow_eq` (`_hm`),
  `pow_eq_pow_mod_of_pow_eq_one` (`_hn`), `rotate_omega_neg` (`_hj`),
  `loadAccCoordShifted_encode` and `encodeAccCoordWords_packingOk` (`_hc`). Unused arguments
  of ported definitions: `addDummies` (`g1`) and `buildQ` (`P`) in `Exec/Kzg/MultiOpen.lean`.
  An unused hypothesis makes a theorem stronger than it reads, so none is a defect; they are
  listed so that a reader does not look for where they are used.
- **Header pass (2026-12-21).** Every file of `Reference` and `Spec` now opens with the
  six-heading module docstring of SPEC.md §13.4, and citations to the earlier project's
  files are gone or re-pointed. Verified by the coordinator: with comments stripped the 50
  files are unchanged; from a build from deleted outputs all 5,182 declarations have the
  same kind, type and value as before; both conformance replays agree. About 150 Rust and
  template line ranges were corrected. What the pass found, beyond stale citations:
  - **The known-answer checks did not gate the build.** 122 `#eval` lines printed a Boolean
    and several comments called them CI gates; nothing failed on `false`. They are `#guard`
    now, so a false check is a build error. All 122 hold.
  - **One site label disagreed with Rust.** `DualMSM.verify` raised its panic with the label
    `msm.rs:288`; the index it models is at `msm.rs:286`. Corrected. `Reference.verify` does
    not use this function.
  - **`Spec/Externals.lean` describes the earlier generator in two respects.** Its
    `-- yul:` citations (about 80) resolve at commit `7730c420` on `formal/baseline`, not at
    the pin; and its docstring said that the generator forwards a fixed gas bound to each
    precompile call, while every template `staticcall` at the pin forwards `gas()`. The
    statements quantify over any forwarded gas, so no statement depends on it; the
    citations are to be re-pointed when the precompile model is connected (Phase 3).
  - **Docstrings that claimed more than their declaration**, all corrected. Those that
    could mislead an auditor:
    - `G1CodecLaws` said that the transcript helper rejects the encoding (0, 0). It checks
      padding and range only; (0, 0) is rejected only for accumulator points
      (`AccumulatorHelpers.yul:152-153`).
    - `compressedRoundtrip` was described as "decompressing returns the point"; it states
      canonicity (a point that decodes from `b` encodes to `b`).
    - `AcceptsProof` and `Accepts` said the calldata is exactly Rust's conversion output;
      `repack` agrees with it under G1 and G2 only.
    - `VerifyingKey.WellFormed` was said to be the side conditions of a theorem that does
      not exist; no theorem uses it.
    - `EvaluationDomain.new`: `1u64 << k` was said to panic in both build profiles; a
      release build masks the shift (F8). `i32::MIN.abs()` likewise does not panic in a
      release build; the port's `i32Abs` keeps the fault and says so.
    - `Evaluated.queries` (permutation): a key with `blinding_factors + 1 ≥ 2^31` opens at
      rotation `-2^31`, not at a positive rotation.
    - Counts in three docstrings were wrong (`permCols`, `Logup.expressions`,
      `partiallyEvaluateIdentities`).
  - **Left as they were:** a few known-answer definitions and structure fields without a
    docstring (`Transcript`, `Verifier`, `Trash`, `Logup`); about 87 lines over 100
    characters in `Spec/Externals.lean` (quotations of the EIPs); the inline citations of
    `Exec/Circuit.lean`'s "not ported" notes, not each re-checked.

## Third pass: runs of the real functions (2026-12-22)

Nineteen parts of the port were run against the real Rust functions on random inputs
(`corpus/function-runs/README.md`): 190,000 runs, no difference in a value, and none in whether Rust returns a value,
an error or a panic. One name of a place differed; it is corrected.

#### H1. STALE (no effect on the verdict), FIXED: a panic of the right-hand product was named after the left-hand one

**Found by:** the first 10,000 random runs of `permutation::expressions`; 3 of them differed in the place of the panic.

**Lean, before:** `Permutation.columnEval` (`Exec/Permutation.lean`) reads the evaluation of a column for both products of
the identity. It named `permutation.rs:246`, `:249` and `:252` for both, and its docstring said that this is where Rust
would report the panic.

**Rust:** that is right for the left product only. The right product reads the evaluation again, at
`permutation.rs:266`, `:269` and `:272`.

**Input:** fewer evaluations of the permutation polynomials than columns, and an advice, fixed or instance evaluation
missing for one of the columns without a partner. The left product stops at the shorter list, so the right one panics first.

**Consequence:** none. Both sides panic, and every panic counts as a rejection. The verifier reads one evaluation for
each column, so the input does not occur there.

**Fixed 2026-12-22**, asked for by the user (PLAN §3 decision 110): `columnEval` takes a flag that says which product reads,
and names the line of that product. The comparison has no exception any more.
