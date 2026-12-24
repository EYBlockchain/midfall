# 06. The KZG accumulator and IVC recursion

Research report, read-only. Working tree `W = /Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011` (commit `41295e8a`).
Paths are relative to `W` unless absolute. "Lean" paths are under `formal/Midfall/`.
Notation: `F` = BLS12-381 scalar field (order `p_r`, 255 bits; Lean `Fr p`), `G1, G2, GT` the pairing groups, `e` the pairing,
`[tau]_2 = s_g2`, `[1]_2 = g2`, `n_g2 = -[1]_2`.

Status of each claim: everything in sections 1 to 3 and 6 was read in the cited file at the cited lines. Section 4(c) (literature) is marked
per item as "fetched" (read from the paper during this session) or "from memory" (not re-verified).

---

## 1. What an accumulator is here

### 1.1 The two MSMs and the named fixed bases

| object | Rust | Lean |
|---|---|---|
| partial MSM `Msm<S>` = `bases: Vec<C>`, `scalars: Vec<F>`, `fixed_base_scalars: BTreeMap<String, F>`; denotes `<scalars, bases> + <fixed_bases, fixed_base_scalars>` with the fixed bases *not stored* | `circuits/src/verifier/msm.rs:40-54` | `structure AccMsm (F G₁ : Type)` with fields `bases : Array G₁`, `scalars : Array F`, `fixedBaseScalars : Array (String × F)` (name-ascending), `Reference/Exec/Accumulator.lean:428-434` |
| accumulator `Accumulator<S> { lhs: Msm<S>, rhs: Msm<S> }` | `circuits/src/verifier/accumulator.rs:64-73` | `structure KzgAcc (F G₁ G₂ Gₜ : Type)` with `lhs rhs : AccMsm F G₁`, `Exec/Accumulator.lean:666-670` |
| invariant: `e(lhs, [tau]_2) = e(rhs, [1]_2)` | module doc `accumulator.rs:14-28` | `rustPairingCheck`, `Reference/AccumulatorVerdict.lean:250-252`; `rustPairingCheck_iff_spec` `:951-955` |
| fixed-base map `fixed_bases(vk_name, vk)`: `"-G" ↦ -G1::generator()`, `"{vk_name}_fixed_com_{i}" ↦ vk.fixed_commitments()[i]`, `"{vk_name}_perm_com_{i}" ↦ vk.permutation().commitments()[i]` | `circuits/src/verifier/mod.rs:89-97` (names), `:113-133` (map), `:138-160` (`fixed_base_names`, names only, insertion order) | `fixedCommitmentName`, `permCommitmentName`, `fixedBaseNames` at `Exec/Accumulator.lean:462-477`; the map for the name `"self_vk"` is `Reference.selfVkFixedBases (vk) : Array (String × G₁)` at `AccumulatorVerdict.lean:232-238` (with `-G = P.g₁⁻¹`, proved by `selfVkFixedBases_minusG` `:1527`), names `selfVkFixedBaseNames` `:242-243` |

`vk_name` is `"self_vk"` for the IVC circuit (`aggregation/src/ivc/circuit.rs:146,163`, `verifier.rs:70,87,127,143`, `prover.rs:68,108`, `setup.rs:37`)
and for the Solidity generator; it is `"inner_vk"` in the aggregation example and the light aggregator
(`aggregation/examples/single_circuit_aggregation.rs:72,261,296`; `aggregation/src/light_aggregator/mod.rs:184,324,335`) and in the unit test
(`circuits/src/verifier/verifier_gadget.rs:1087,1160`).

Why fixed bases are named and not stored: the in-circuit verifier never holds the verifying key's commitments.
`AssignedVk` has exactly one in-circuit field, `transcript_repr` (`circuits/src/verifier/mod.rs:54-70`: "The only in-circuit field is the
`transcript_repr`... fixed commitments are dealt with off-circuit, i.e., the resulting accumulator of `VerifierGadget::prepare` contains the
scalars of the fixed-commitments, in the `fixed_base_scalars` field (of its RHS)"). Every term of the inner proof's final MSM whose base is a
verifying-key commitment or the generator is carried as *a scalar under a name*; the group element is supplied only by whoever finally calls
`check`.

Evaluation: `Msm::eval(fb) = Σ_i scalars[i]·bases[i] + Σ_{(k,s)} s·fb[k]`, panicking when a key is absent from `fb`
(`msm.rs:149-161`, panic `:154`). Lean: `AccMsm.eval` (total, identity on a miss) `Exec/Accumulator.lean:519-523`; `AccMsm.evalChecked`
(with both Rust panics) `:536-543`; `evalChecked_eq_ok` `:546`, `evalChecked_of` `:559`.

### 1.2 `collapse`

`Msm::collapse` (`msm.rs:131-137`): replace `(bases, scalars)` by `([Σ scalars[i]·bases[i]], [1])`, keep `fixed_base_scalars`.
`Accumulator::collapse` does both sides (`accumulator.rs:210-213`). `fully_collapse(fb) = (lhs.eval fb, rhs.eval fb)` (`accumulator.rs:217-219`).
Lean: `AccMsm.collapse` `Exec/Accumulator.lean:585-588`, `KzgAcc.collapse` `:777-780`, `KzgAcc.fullyCollapse` `:786-789`.
In-circuit twin: `AssignedMsm::collapse` (`msm.rs:412-430`, one in-circuit variable-base MSM, the resulting scalar is the *constant* one,
`:427`), `AssignedAccumulator::collapse` (`accumulator.rs:357-365`). `collapse` preserves `eval` for every `fb`; that fact is not yet a Lean
theorem (there is `accMsm_eval_single` at `AccumulatorVerdict.lean:872` for the one-base shape only).

"Collapsed shape" = one base and one scalar per side, no fixed-base scalars on the left, on the right none or exactly the names of the key:
Lean `structure CollapsedShape` at `AccumulatorVerdict.lean:262-275`. In-circuit, `VerifierGadget::assign_collapsed_accumulator`
(`verifier_gadget.rs:181-206`) witnesses exactly this shape and *constrains both carried scalars to the constant 1* (`:200-201`).

### 1.3 `from_dual_msm`: how one proof's deferred pairing becomes an accumulator

The plonk verifier's `prepare` returns a `DualMSM { left, right }` (`proofs/src/poly/kzg/msm.rs:193-198`) with, at the end of the KZG
multi-open (`proofs/src/poly/kzg/mod.rs:540-558`),

    left  = 1·π                                   (label Custom("π"))
    right = final_com + x3·π + v·(-G)             (labels of final_com's terms, then Custom("π"), Custom("-G"))

and `DualMSM::check` is `e(left, s_g2)·e(right, n_g2) = 1`, i.e. `e(π, [tau]_2) = e(final_com + x3·π − v·G, [1]_2)`
(`proofs/src/poly/kzg/msm.rs:284-308`).

`Accumulator::from_dual_msm(dual_msm, prefix, fixed_bases)` (`accumulator.rs:82-133`) splits each side term by its `CommitmentLabel`:

* `Fixed(i)` → `fixed_base_scalars[prefix_fixed_com_i] := scalar`, after `assert_eq!(fixed_bases.get(&name), Some(base))` (`:103-107`);
* `Permutation(i)` → `fixed_base_scalars[prefix_perm_com_i] := scalar`, same assertion (`:108-112`);
* `Custom("-G")` → `fixed_base_scalars["-G"] := scalar`, same assertion (`:113-116`);
* anything else stays in `bases`/`scalars` (`:117-120`).

Note `BTreeMap::insert` *overwrites*: if the same fixed label occurred twice on one side the earlier scalar would be lost. (Whether
`prepare` can emit the same `Fixed(i)` label twice on one side was not checked in this session; the in-circuit path uses `add_msm`, which
*adds* (`msm.rs:384-405`). This is a difference between the off-circuit and in-circuit constructions worth a lemma or a counter-check.)

Lean: `KzgAcc.fromDualMsm` `Exec/Accumulator.lean:695-736` (with the three assertions as `Fault.panic`, and `accMapInsert` reproducing the
overwrite, `:439-447`).

In-circuit twin: `kzg::multi_prepare` builds the same thing directly as an `AssignedAccumulator`:
`left = AssignedMsm::from_term(one, π)`, `right = final_com + (v under the fixed name "-G") + x3·π`
(`circuits/src/verifier/kzg.rs:468-486`), where fixed and permutation commitments entered as `AssignedMsm::from_fixed_term(one, name)`
(`kzg.rs:242-255`; call sites `verifier_gadget.rs:802-825`) and the simple-selector fixed columns of the linearization commitment entered
the same way (`verifier_gadget.rs:481-492`).

### 1.4 `accumulate`: the fold

Off-circuit, `Accumulator::accumulate(accs: &[Self]) -> Self` (`accumulator.rs:221-239`):

    hash_input = concat_i AssignedAccumulator::as_public_input(accs[i])           (:224-225)
    r          = <S::SpongeChip as HashCPU<F, F>>::hash(&hash_input)               (:227)   -- Poseidon over F
    rs[i]      = r^i,  i = 0..n-1                                                  (:228)
    rs[i]      = truncate_off_circuit(rs[i])   under feature "truncated-challenges" (:229-230)
    acc        = accs[0];  for i ≥ 1:  acc.lhs += rs[i]·accs[i].lhs,  acc.rhs += rs[i]·accs[i].rhs   (:232-236)

`Msm::accumulate_with_r(self, other, r)` (`msm.rs:163-181`): bases concatenated, `other`'s scalars multiplied by `r`, fixed-base scalars
merged by name with `+= r·value`.

So: **result = accs[0] + Σ_{i≥1} T(r^i)·accs[i]** on both sides, with `T` the identity or the truncation.

* The scalar: one Poseidon hash (`S::SpongeChip = PoseidonChip<F>`, `circuits/src/verifier/types.rs:137`) of the concatenated public-input
  encodings of *all* the input accumulators, each in the order "lhs MSM, rhs MSM" (`accumulator.rs:252-261`), each MSM in the order "all base
  points (x limbs, y limbs, identity flag), all scalars, all fixed-base scalars in name order" (`msm.rs:210-221`).
  Not in the preimage: the fixed bases themselves, the verifying key, any domain tag, the number of accumulators, the lengths of the parts.
* Truncation: `truncate_off_circuit(s)` keeps the low `ceil(ceil(NUM_BITS/8)/2)` bytes of the little-endian canonical representation
  (`circuits/src/verifier/utils.rs:110-120`). For BLS12-381 `NUM_BITS = 255`, so 16 bytes: `T(s) = s.val mod 2^128`.
  **Each power is truncated separately** (`T(r^i)`, not `T(r)^i`); `T(r^0) = 1`.
* In-circuit twin: `AssignedAccumulator::accumulate` (`accumulator.rs:382-415`): same hash input computed in-circuit by
  `acc_pi_chip.as_public_input` (`:391-397`, which is `VerifierGadget`'s impl at `verifier_gadget.rs:123-134`), `r = sponge_chip.hash(...)`
  (`:399`), `truncated_powers` (`utils.rs:290-317`, the in-circuit `truncate` at `:122-141` is a bit decomposition with canonicity enforced:
  `assigned_to_le_bits(layouter, x, None, true)`), then the same loop (`:408-412`).

Lean: `KzgAcc.accumulate (F : Features) (numBits : Nat) (r : Fr p) (accs : Array (KzgAcc …)) : Except Fault (KzgAcc …)` at
`Exec/Accumulator.lean:810-829`. **The scalar `r` is an argument; the Poseidon sponge is not ported** (module docstring `:29-36` and
`:112-114`; `:885-887`). The shape is ported faithfully: `rs = if F.truncatedChallenges then truncatedPowers numBits r n else powers r n`
(`truncatedPowers = (powers r n).map (truncate numBits)`, `Reference/Exec/Arith.lean:319-344`), first accumulator unscaled, the rest merged by
`AccMsm.accumulateWithR` (`:575-581`). An empty input is the Rust panic (`:818`).

Callers and arities (all in this repository):

| caller | n | truncated? |
|---|---|---|
| IVC circuit `verifier_gadget.accumulate(layouter, &[prev_proof_acc, prev_acc])` (`aggregation/src/ivc/circuit.rs:205`) | 2 | per feature |
| IVC prover `Accumulator::accumulate(&[proof_acc, self.acc.clone()])` (`prover.rs:112`, `:229`) | 2 | per feature |
| IVC verifier `Accumulator::<S>::accumulate(&[proof_acc, instance.acc.clone()])` (`verifier.rs:91`, `:145`) | 2 | per feature |
| aggregation example, transition and circuit (`examples/single_circuit_aggregation.rs:266`, `:327`) | 2 | example requires `truncated-challenges` (`aggregation/Cargo.toml`) |
| light aggregator `accumulate(&proof_accs)` (`light_aggregator/mod.rs:211-217`, `:333`) | `NB_PROOFS` | **never**: the module is compiled only without `truncated-challenges` (`aggregation/src/lib.rs:12-15`) |

So in this code base a truncated fold always has `n = 2`, and a fold with `n > 2` always uses full powers. Section 4(a) depends on this.

### 1.5 `check`

`Accumulator::check(&self, params, fixed_bases) -> bool` (`accumulator.rs:135-149`; trace twin `:151-173`): evaluate both sides with
`Msm::eval`, wrap each point as a one-term `MSMKZG::from_base`, run `DualMSM::new(lhs, rhs).check(params)`.
Lean: `KzgAcc.check : … → Except Fault Bool` `Exec/Accumulator.lean:751-761`; `kzgAcc_check_iff` (`AccumulatorVerdict.lean:906-910`):

    KzgAcc.check a params fb = .ok true ↔
      a.lhs.evalChecked fb = .ok (a.lhs.eval fb) ∧ a.rhs.evalChecked fb = .ok (a.rhs.eval fb) ∧
        rustPairingCheck params (a.lhs.eval fb) (a.rhs.eval fb)

`Accumulator::trivial(names)` = `lhs ([O],[1],{})`, `rhs ([O],[1],{n ↦ 0})` (`accumulator.rs:175-188`); Lean `KzgAcc.trivial` `:769-773`.

### 1.6 Public-input encodings A and B

Common coordinate codec (one base-field element `c` as two `F` words): `v = (c − 1) mod p_base`, seven 56-bit limbs, packed four per word:
`W0 = v mod 2^224`, `W1 = v div 2^224` (`circuits/src/field/foreign/field_chip.rs:126-139`, `util.rs:81-106`).
A point is `enc(x) ‖ enc(y) ‖ [is_id]` with `(x, y) = (0, 0)` for the identity (`circuits/src/ecc/foreign/ecc_chip.rs:226-239`).
Lean: `encodeAccCoordWords` `Exec/Accumulator.lean:305-312`, `AccMsm.asPublicInputPoint` `:605-617`, `AccMsm.asPublicInput` `:634-645`,
`KzgAcc.asPublicInput` `:836-845` (= `encodeAccInstances` `:857-865`); reader side `accCoord` `AccumulatorVerdict.lean:97-100`,
`accPoint` `:118-121`.

**Encoding A, "point and scalar"** (`AccumulatorEncoding::new`, `proofs/solidity-verifier/src/api.rs`; Lean kind `.pointAndScalar`,
`Exec/Accumulator.lean:202-209`): at offset `o`, 12 words then an optional tail:

    o+0..3  x_L, y_L (2 words each)     o+4  flag_L     o+5  s_L
    o+6..9  x_R, y_R                    o+10 flag_R     o+11 s_R
    o+12+j  t_j  (j < T),  T = 0  or  T = 1 + #fixed + #perm   -- rhs fixed-base scalars in name order

It is exactly `AssignedAccumulator::as_public_input` of a *collapsed* accumulator (`accumulator.rs:252-261`, `msm.rs:210-221`); for a
non-collapsed one the Rust layout is "all points, then all scalars" and the reader would read the wrong slots.
Lean reader: `accSideA` `AccumulatorVerdict.lean:148-156`, `readAccA` `:170-181`; round trip `readAccA_asPublicInput` `:748`.
Denotation: `L = s_L·P_L`, `R = s_R·P_R + Σ_j t_j·B(n_j)`, with `B` = `selfVkFixedBases vk`
(`accumulatorOk_pointAndScalar_iff`, `AccumulatorVerdict.lean:1324-1341`).

**Encoding B, "point pair"** (`AccumulatorEncoding::point_pair`; Lean `.pointPair`): exactly 8 words at `o`, `x_L, y_L, x_R, y_R`, no flag,
no scalar, no tail, and `o + 8 = inst.size`. Neither point may be the identity. It denotes the *fully collapsed* pair `(L, R)`.
Its Rust producer (`wrap_acc_public_input`) is in another repository (Moonlight); see `formal/docs/accumulator-study.md` §3.2.
Lean reader: `readAccB` `AccumulatorVerdict.lean:196-205`, `pointPairAcc` `:185-187`, encoder `pointPairPublicInput` `:293-296`, round trip
`readAccB_pointPairPublicInput` `:1029`, non-identity `readAccB_ne_one` `:1120`; verdict form `accumulatorOk_pointPair_iff` `:1373-1383`.

Which encoding the IVC instance of this repository uses: `IvcCircuit::format_instance` (`aggregation/src/ivc/circuit.rs:125-131`) is

    [vk_repr] ++ T::format_public_input(state) ++ AssignedAccumulator::as_public_input(acc)

with `acc` collapsed (`prover.rs:112-113`) and carrying every fixed-base name on the right (`circuit.rs:162-173`): this is **A with the full
tail and `s_L = s_R = 1`**, at offset `o = 1 + |fmt(state)|`.

---

## 2. What the in-circuit verifier computes and constrains

### 2.1 The gadget: all of `prepare`, with a Poseidon transcript, and no pairing

`circuits/src/verifier/verifier_gadget.rs` (1194 lines) is an in-circuit re-implementation of `Verifier::prepare`
(`proofs/src/plonk/verifier.rs:659-696`; Lean `Verifier.prepare`, `Reference/Exec/Verifier.lean:1108-1121`). Its output is an
`AssignedAccumulator`: the two sides of the deferred pairing as in-circuit MSMs. **The pairing itself is never computed in a circuit.**

| Step | In-circuit code | Notes |
|---|---|---|
| stated restrictions | `verifier_gadget.rs:14-20` | single phase; exactly one instance column |
| `parse_trace` | `:304-399` | absorbs the vk's `transcript_repr` (`:326`), the committed instance points (`:328-330`), the instance length then the values (`:332-336`); `assert_eq!(cs.phases().count(), 1)` (`:340`, a Rust assertion at synthesis, not a constraint); squeezes theta, beta, gamma, the trash challenge, y |
| linearization commitment | `compute_linearization_commitment` `:436-501` | fixed selector columns enter by name through `from_fixed_term` (`:481-492`) |
| algebraic checks and queries | `verify_algebraic_constraints` `:511-846` | `x` squeezed at `:550`; only rotations -1, 0, 1 (anything else panics, `:768`); ends in `kzg::multi_prepare` (`:836`) |
| KZG multi-open, deferred | `circuits/src/verifier/kzg.rs:325-487` | `x1`, `x2` (`:349-350`), truncated powers of `x1`, `x3` truncated (`:398-402`), truncated powers of `x4`; result `left = pi`, `right = final_com + v * "-G" + x3 * pi` (`:468-486`) |
| entry point | `prepare` `:856-880` | returns the `AssignedAccumulator` |

* **Hash.** The transcript is a Poseidon sponge over the native field: `transcript_gadget.rs:14-162`; `BlstrsEmulation` sets
  `F = midnight_curves::Fq` (the BLS12-381 scalar field), `C = G1Projective`, `Hash = PoseidonState<F>`, `SpongeChip = PoseidonChip<F>`
  (`circuits/src/verifier/types.rs:129-137`). The fold scalar `r` of section 1.4 uses the same sponge chip.
* **What the verifying key is in a circuit.** `AssignedVk` (`circuits/src/verifier/mod.rs:54-70`) holds `vk_name`, the evaluation domain and
  the constraint system as *Rust-side constants of the circuit*, and one assigned value: `transcript_repr`. The fixed and permutation
  commitments are **not** in the circuit: every term on one of them becomes a named fixed-base scalar (`"{vk_name}_fixed_com_{i}"`,
  `"{vk_name}_perm_com_{i}"`, `mod.rs:89-97`; `"-G"` at `:119`). `transcript_repr` is either a public input
  (`assign_vk_as_public_input`, `verifier_gadget.rs:228-257`) or a circuit constant (`assign_fixed_vk`, `:262-288`).
* **Parsing is total.** `read_point` / `read_scalar` assign a default value when the bytes do not parse, so that dummy proofs can be
  synthesized, and the gadget does not check that the proof has no trailing bytes (`transcript_gadget.rs`, same range). The native
  `Reference.verify` does check it (`t.assertEmpty`, `Reference/Verdict.lean:88-94`).
* **A corner constraint.** `evaluate_lagrange_polynomials` makes the circuit unsatisfiable when `x^n = 1` (`circuits/src/verifier/utils.rs:151-175`).
* **Shape match with `Reference.verify`.** `Reference.verify` runs `prepare` with one public-input column and a committed instance equal to
  the identity (`Verdict.lean:88-94`: `prepare E F vk [[1]] [[inst.toList]]`). That is the shape the gadget supports and the IVC circuit uses
  (`ivc/circuit.rs:182` `id_point`; `ivc/verifier.rs:75-83` passes `[C::identity()]`). And `VerifyingKey.WellFormed.singlePhase`
  (`Reference/Exec/VerifyingKey.lean:163`) already restricts the supported keys to one phase. So **the recursion theorem only ever needs the
  plain (challenge-free) corollary of the relation** (decision 5): the in-circuit verifier cannot verify a multi-phase inner circuit.

### 2.2 Folding in a circuit

`circuits/src/verifier/accumulator.rs:291-415` and `circuits/src/verifier/msm.rs:310-499`:

* `AssignedAccumulator::assign` (`accumulator.rs:291-320`), `AssignedMsm::assign` (`msm.rs:310-347`): witness an accumulator of a given
  shape.
* `assign_collapsed_accumulator` (`verifier_gadget.rs:181-206`): witness an accumulator in collapsed shape and **constrain both carried
  scalars to 1** (`:200-201`).
* `scale_by_bit` (`accumulator.rs:330-342`): multiply every scalar by a bit.
* `accumulate` (`accumulator.rs:382-415`): the fold of section 1.4, with `r` computed by the Poseidon chip on
  `as_public_input(accs[0]) ++ ... ++ as_public_input(accs[n-1])`, powers by `utils.rs:270-288`, truncation by `utils.rs:122-141`
  (`truncated_powers` `:290-317`), and per-side `accumulate_with_r` (`msm.rs:485-499`), which merges fixed-base scalars by **adding**
  on equal names (`add_msm`, `msm.rs:384-405`).
* `collapse` (`accumulator.rs:357-365`; `msm.rs:412-430`, carried scalar = the constant one, `:427`) and `fully_collapse`
  (`accumulator.rs:371-380`; `msm.rs:438-460`, where the fixed bases are `assign_fixed` circuit constants).

### 2.3 The IVC step circuit and its relation

`aggregation/src/ivc/circuit.rs` (234 lines).

* Instance `IvcInstance { vk_repr, state, acc }` (`:38-43`, with the comment that `vk_repr` must not be trusted as given); witness
  `IvcWitness` (`:59-65`): the previous state, the previous accumulator, the previous proof, the transition witness.
* Public inputs (`format_instance`, `:125-131`): `[vk_repr] ++ fmt(state) ++ as_public_input(acc)`.
* Synthesis (`circuit`, `:134-214`):
  1. `self_vk := assign_vk_as_public_input("self_vk", ...)` (`:144-150`): the circuit's **own** domain and constraint system as constants,
     `vk_repr` as a public input.
  2. `state = T(prev_state, w)` constrained by the user transition (`:155-160`).
  3. `prev_acc` witnessed in collapsed shape over `fixed_base_names("self_vk", ...)`, scalars constrained to 1 (`:162-173`).
  4. `prev_pi := [vk_repr] ++ fmt(prev_state) ++ as_public_input(prev_acc)` (`:175-180`): the **same** `vk_repr` cell.
  5. `pa := prepare(self_vk, committed instance = identity (:182), prev_pi, prev_proof)` (`:186-192`).
  6. `b := not is_genesis(prev_state)`; `pa' := scale_by_bit(pa, b)` (`:196-203`).
  7. `acc' := accumulate([pa', prev_acc])` (`:205`); `acc := collapse(acc')` (`:207-211`); `acc` constrained equal to the public input (`:213`).

**The step relation, as the Rust implements it.** Write `asPI` for `as_public_input`, `T128` for the truncation of section 1.4 (identity
without `truncated-challenges`), `P` for the Poseidon sponge, `prep_P` for `prepare` with the Poseidon transcript. The public inputs
`[vk_repr] ++ fmt(state) ++ asPI(acc)` are in the relation iff there exist `prev_state, w, prev_acc, prev_proof` with

    (R1)  state = T(prev_state, w)
    (R2)  prev_acc is collapsed over the names of "self_vk", with both carried scalars equal to 1
    (R3)  pa   = prep_P(cs, domain of the circuit itself; transcript_repr := vk_repr; committed instance := identity;
                        instance := [vk_repr] ++ fmt(prev_state) ++ asPI(prev_acc); proof := prev_proof)
                 (fixed and permutation commitments left as names "self_vk_...")
    (R4)  pa'  = pa with every scalar multiplied by b,   b = 0 if is_genesis(prev_state), else 1
    (R5)  r    = P(asPI(pa') ++ asPI(prev_acc))
    (R6)  acc  = collapse(pa' + T128(r) * prev_acc)

Observations that matter for the theorem:

* **`prev_acc` is not constrained to be trivial at genesis.** It is a free witness of collapsed shape, folded with weight `T128(r)`. The
  honest prover uses `Accumulator::trivial` (`ivc/setup.rs`; `ivc/prover.rs:60-142`, with the comment at `:72-85` on the genesis `r`). So a
  cheating `prev_acc` at genesis is caught by the *final* check, with the fold error of section 4.1, and not by the circuit.
* **`is_genesis` and `decider` are user code** (`aggregation/src/ivc/mod.rs`, traits `IvcState`, `IvcTransition`): the relation is
  parametric in them.
* **One `vk_repr` for the whole chain**: step 4 passes the circuit's own public `vk_repr` down as the first public input of the previous
  proof. Whoever checks `vk_repr` once at the top fixes it at every depth.
* **The circuit has no depth counter.** Depth is bounded only if the user's state carries a counter and `decider`/`T` bound it
  (`aggregation/examples/ivc.rs`: `PoseidonChain` has `cnt`, genesis is `cnt = 0 and val = 0`, `decider` is `true`).
* The relation speaks of `prep_P`, a verifier **with the Poseidon transcript**. `Reference.verify` takes `H : Hash` with
  `Hash := Bytes -> H256` (`Reference/Exec/Native.lean:110`): a byte-absorbing, 256-bit-squeezing transcript. The Poseidon transcript
  absorbs field elements and squeezes a field element. **The inner verifier is therefore not an instance of `Reference.verify`** as ported;
  see hazard H2 in section 6.

### 2.4 Other circuits that use the gadget (evidence for the patterns)

* Gadget test `test_verify_proof` (`verifier_gadget.rs:1115-1193`): `MockProver`; inner vk as public input; collapsed accumulator as public
  input.
* `aggregation/examples/single_circuit_aggregation.rs:56-345`: the IVC *state* carries a second accumulator `inner_acc` with prefix
  `"inner_vk"` (`assign_fixed_vk`, `:294-300`); the decider checks `inner_acc.check` (`:167`); the folds have two inputs (`:266`, `:327`).
  Two accumulators with different vk prefixes coexist in one instance.
* `aggregation/src/light_aggregator/mod.rs:1-420`: an `NB_PROOFS`-way `accumulate` (`:211-217`, `:333`), with committed scalars and an inner
  product argument; compiled **only without** `truncated-challenges` (`aggregation/src/lib.rs:12-15`).
* Solidity test `proofs/solidity-verifier/tests/ivc_keccak_solidity.rs`: a two-leaf tree decider. `assign_fixed_vk("ivc_vk")` (`:587-593`);
  per leaf, `prepare` then `accumulate([proof_acc, outer_acc])` (`:618-625`); then `accumulate(&leaf_accs)` (`:629`); an in-circuit
  `fully_collapse` over the *fixed* IVC bases (`:260-288`); the public `final_acc` is collapsed with **no names** (`:580-585`: encoding A
  with an empty tail); the native check is `final_acc.check(params, {})` (`:1020`).
* `aggregation/tests/ivc_keccak_final.rs` (214 lines, `#[ignore]`): a one-step chain; `verify_final` accepts the Keccak final proof and the
  Poseidon `verify` rejects it.

**Two patterns.**

* **(P1) IVC, final step.** Outer circuit = the IVC circuit = inner circuit. Public inputs: encoding A with the full tail and carried scalars
  1; the tail is evaluated on the outer vk's own commitments (`"self_vk"`).
* **(P2) Decider / wrap.** Outer circuit differs from the inner one. The inner vk's commitments are circuit constants; the accumulator is
  fully collapsed in the circuit; the public inputs carry `(L, R)` only (encoding A with an empty tail, or encoding B).

`accumulatorOk` (`Reference/AccumulatorVerdict.lean:338-346`) evaluates the tail on `selfVkFixedBases vk` of the vk being verified. It is
therefore meaningful for P1, and for P2 only with an empty tail.

---

## 3. How final verification uses the accumulator

Three verdicts exist. `K = (K_L, K_R)` is the pair of the final proof's own deferred pairing; `A = (A_L, A_R)` the evaluated accumulator
read from the public inputs; `delta(X) = e(X_L, [tau]_2) - e(X_R, [1]_2)` in `GT` (Lean `pairingDefect`, `Spec/Exclusions.lean:433-435`).

**(V1) Rust native, one batched check.** `IvcVerifier::verify` (`aggregation/src/ivc/verifier.rs:55-97`, Poseidon transcript) and
`verify_final` (`:110-151`, Keccak transcript, same body):

    instance.vk_repr == vk.transcript_repr()                               (:62)
    state.decider()                                                        (:66)
    fixed_bases = fixed_bases("self_vk", vk)                               (:70)
    dual_msm = prepare(vk, [identity], format_instance(instance), proof)   (:72-83)
    transcript.assert_empty()                                              (:85)
    proof_acc = from_dual_msm(dual_msm, "self_vk", fixed_bases)            (:87)
    acc = accumulate([proof_acc, instance.acc])                            (:91)   r = Poseidon sponge; weight 1 on the proof, T128(r) on instance.acc
    acc.check(params, fixed_bases)                                         (:92)

  i.e. `delta(K) + T128(r) * delta(A) = 0`, with `r = P(asPI(proof_acc) ++ asPI(instance.acc))`.

**(V2) The Lean verdict, two separate checks.** `Reference.Accepts` (`Reference/Accepts.lean:88-95`):

    exists pi inst,  inst.size = ni
                  /\ verify E H F params vk inst pi = .ok ()               -- prepare; assertEmpty; DualMSM.check   (delta(K) = 0)
                  /\ repack E H F vk inst pi = some cd
                  /\ accumulatorOk E params vk acc inst                    -- readAcc; KzgAcc.check                 (delta(A) = 0)

  `accumulatorOk` (`AccumulatorVerdict.lean:338-346`) is `True` for `acc = none`, else
  `exists a, readAcc E.g1 vk enc inst = some a /\ KzgAcc.check a params (selfVkFixedBases vk) = .ok true`, and
  `kzgAcc_check_iff` (`:906-910`) turns the check into "no panic on either side and `rustPairingCheck params (a.lhs.eval fb) (a.rhs.eval fb)`".
  The docstring (`:332-334`) records that this is the two-check form of the repository's tests and of the wrapper's verifier, **not**
  `verify_final`'s batched form. **`Accepts` checks neither `inst[0] = vk.transcriptRepr` nor a decider** (V1 does, `:62`, `:66`).

**(V3) The contract, one batched check with a Keccak scalar.** `alpha = keccak256(tag || eip(K_R) || eip(K_L) || eip(A_R) || eip(A_L)) mod r`,
with `0` replaced by `1`, **not truncated**; the check is `e(K_R + alpha A_R, [1]_2) * e(K_L + alpha A_L, -[tau]_2) = 1`, i.e.
`delta(K) + alpha * delta(A) = 0`. Lean: `batchAlpha` (`Spec/Exclusions.lean:601-603`), `batchedPairingCheck` (`:455-457`),
`pairingDefect_batched` (`:461-464`), the excluded event A3 `AccPairingCancels` (`:808-812`), `not_accepts_of_accPairingCancels` (`:1267`).

**How they relate** (all by linearity of `delta`):

| Implication | Status |
|---|---|
| V2 implies V1's equation, V2 implies V3's equation | unconditional (`batchedPairingCheck_of_both`, `Spec/Exclusions.lean:479`, for V3; the same algebra for V1, not yet a Lean theorem) |
| V3 implies V2 | except on A3 (`delta(K) != 0`, `delta(A) != 0`, `delta(K) + alpha delta(A) = 0`); already modelled |
| V1 implies V2 | except when `T128(r)` hits the single bad value: section 4.1, error about `2^-128` per sponge query under truncation; **not** modelled in Lean (the sponge is not ported, `KzgAcc.accumulate` takes `r` as an argument, `Reference/Exec/Accumulator.lean:810-829`) |

Consequences for the specification:

* Since the theorems are about `Reference.Accepts` (V2), **no fold happens at the outermost level**: the outermost accumulator check is a
  plain pairing equation, and the Poseidon sponge is needed only to describe what the *circuits* constrain (hypothesis (b), section 4.2).
* A statement about V1 (`verify_final`) is a corollary of V2's plus the fold bound, and needs a model of the sponge.
* A statement about V3 (the contract) is V2's plus A3; this layer exists.

---

## 4. The security statements, at paper level

Throughout: `GT` has prime order `p` (the BLS12-381 scalar-field order, `p ~ 2^254.86`); `fb` is a fixed-base map (name to `G1` point);
`L_a = eval(a.lhs, fb)`, `R_a = eval(a.rhs, fb)`; `delta(a) = e(L_a, [tau]_2) - e(R_a, [1]_2)`. With `n_g2 = -[1]_2`
(`rustPairingCheck_iff_spec`, `AccumulatorVerdict.lean:951-955`), `check(a) = ok true` iff evaluation does not panic and `delta(a) = 0`.

### 4.1 (a) Deferred-check soundness: if the fold passes, every input passed

The fold of `a_0, ..., a_{n-1}` with weights `w_1, ..., w_{n-1}` is `a* = a_0 + sum_{i>=1} w_i * a_i`, where
`w_i = r^i` without `truncated-challenges` and `w_i = T128(r^i)` with it (`T128(s)` = the integer `s mod 2^128` read back into the field:
`truncate`, `Reference/Exec/Arith.lean:319-322`, with `nbBytes = ceil(ceil(numBits/8)/2) = 16` for `numBits = 255`). The weight on `a_0` is
always 1.

**Lemma A (linearity; unconditional, pure algebra).** If every side of every `a_i` has as many bases as scalars, then
`L_{a*} = L_{a_0} + sum w_i L_{a_i}`, likewise for `R`, hence

    delta(a*) = delta(a_0) + sum_{i=1}^{n-1} w_i * delta(a_i),        and   delta(collapse(a)) = delta(a).

The size hypothesis is necessary in the Lean port: `AccMsm.eval` zips `scalars ++ fixed scalars` with `bases ++ fixed bases`
(`Accumulator.lean:519-523`, `msmSpecific` is a `zip`, `Exec/Kzg/Msm.lean:86-90`), so unequal sizes shift the pairing-up. `evalChecked`
(`:536-543`) tests exactly this. Duplicate names in a fixed-base map do not break linearity (`accMapInsertAdd` adds to the first match;
`eval` sums every entry).

**Lemma B (the easy direction; unconditional).** If `delta(a_i) = 0` for all `i` then `delta(a*) = 0`. This is the
"holds unconditionally" direction of the Rust module comment (`circuits/src/verifier/accumulator.rs:14-28`).

**Lemma C (the bad set; unconditional, pure algebra).** Suppose `delta(a_i) != 0` for some `i`.

* (C2) `n = 2`: the set `B = { t in F : delta(a_0) + t * delta(a_1) = 0 }` has **at most one element**. (If `delta(a_1) = 0` then
  `delta(a_0) != 0` and `B` is empty; otherwise two solutions `t != t'` give `(t - t') delta(a_1) = 0`, impossible in a vector space over
  the field `F`.) Only "`GT` is an `F`-vector space" is used: no pairing non-degeneracy, no discrete-log assumption.
* (Cn) any `n`, **full powers**: `{ r in F : sum_{i=0}^{n-1} r^i delta(a_i) = 0 }` has at most `n - 1` elements (a non-zero polynomial of
  degree at most `n - 1` with coefficients in a one-dimensional `F`-space).
* (CT) truncation fibre: for every `t`, `|{ r in F : T128(r) = t }| <= ceil(p / 2^128)`.

**Theorem D (deferred-check soundness, random-oracle model for the sponge).** Let the sponge be a random oracle `rho` with uniform outputs
in `F`. Fix `params`, `fb` and a shape `S` (number of inputs `n`, and for each input the number of bases and the list of names) such that
the public-input encoding is injective on accumulators of shape `S`. For every adversary that makes at most `Q` queries to `rho` and outputs
`(a_0, ..., a_{n-1})` of shape `S`:

    Pr[ check(fold_rho(a_0, ..., a_{n-1})) = true   and   exists i, check(a_i) != true ]   <=   (Q + 1) * beta,

    beta = 1 / p                                   for n = 2, full powers
    beta = (n - 1) / p                             for any n, full powers
    beta = ceil(p / 2^128) / p  <  2^-128 + 1/p    for n = 2, truncated powers        (BLS12-381: beta ~ 2^-128)

Proof sketch. A query input determines at most one tuple of shape `S` (injectivity), hence the defects `delta(a_i)` (because `fb` is fixed
independently of `rho`). Its answer `r` is uniform and independent of them, so by Lemma C the fold passes on a tuple with a non-zero defect
with probability at most `beta`. Union bound over the adversary's `Q` queries and the verifier's own.

What the statement needs and does not need:

* **Needed**: bilinearity of `e`; `GT` an `F`-vector space (prime order); the random-oracle model for the sponge; an injective encoding at a
  fixed shape; `fb` (the verifying key's commitments and `-G`) fixed before `r` is drawn.
* **Not needed: the algebraic group model, q-DLOG, or any hardness assumption.** The property is statistical over `r`. (Your reading is
  right.) The AGM and q-DLOG enter only one step later, to go from "`delta` of one proof's deferred pairing is zero" to "the proof is valid".
* It is also why the literature's accumulation *soundness* (section 4.3.2) holds here with an explicit, hardness-free error.

**What truncation changes.**

1. The count: the bad set of weights is the same, but its pre-image under `T128` has up to `ceil(p / 2^128)` elements instead of 1. The
   error per query goes from `1/p ~ 2^-255` to about `2^-128`.
2. The method, for `n > 2`: the weights are `T128(r^i)` (each power truncated separately, `Arith.lean:342-344`, not `T128(r)^i`), which is
   not a polynomial in `r`, so the root count (Cn) does not apply. **I know of no simple rigorous bound for `n > 2` truncated**, and I
   recommend not stating one. This costs nothing here: every fold compiled with `truncated-challenges` in this repository has `n = 2`
   (section 1.4; the only wider fold is in `light_aggregator`, compiled only without the feature, `aggregation/src/lib.rs:12-15`).
3. The value `T128(r) = 0` is possible (probability about `2^-128`): the second input is then ignored altogether. It is inside the bound
   (it is the bad value when `delta(a_0) = 0`), and it is how a false `prev_acc` at genesis could pass.

**Where Theorem D is used.** Not at the outermost level of `Reference.Accepts` (two separate checks, section 3). It is used (i) for every
fold that a *circuit* constrains (section 4.2, 4.4) and (ii) for the corollary about V1 (`verify_final`).

### 4.2 (b) The hypothesis on the outer circuit, exactly

The in-circuit verifier is not formalised; what is assumed about it is one implication, about the **abstract circuit** (not about the key):

> **Hypothesis `StepSound` (soundness direction).** For all public inputs `inst` and witnesses `w`: if the IVC circuit's constraints are
> satisfied by `(inst, w)`, then there are `vk_repr, state, acc, prev_state, tw, prev_acc, prev_proof, pa'` such that
>
> 1. `inst = [vk_repr] ++ fmt(state) ++ asPI(acc)`, with `acc` collapsed over the names of `"self_vk"` and carried scalars 1;
> 2. `state = T(prev_state, tw)`;
> 3. `prev_acc` is collapsed over the same names, carried scalars 1;
> 4. with `prev_inst := [vk_repr] ++ fmt(prev_state) ++ asPI(prev_acc)`:
>    either `is_genesis(prev_state)` and `pa'` evaluates to `(0, 0)` under every `fb`,
>    or `pa'` evaluates, under the fixed bases of any key `vk'` that has the circuit's `cs` and domain and `transcript_repr = vk_repr`, to the
>    two sides of the deferred pairing that the **inner verifier** computes on `(vk', prev_inst, prev_proof)` (and that verifier does not
>    fail before the pairing);
> 5. `r = P(asPI(pa') ++ asPI(prev_acc))` and `acc = collapse(pa' + T128(r) * prev_acc)`.

Remarks:

* Clause 4 is deliberately **semantic** (about what `pa'` evaluates to), not syntactic (`pa' = from_dual_msm(prepare(...))`). The syntactic
  form would import hazard H6 (`from_dual_msm` overwrites on a repeated label, the circuit adds). Clause 5 still pins the syntactic `pa'`
  through the hash input, which is all the fold bound needs.
* "The inner verifier" is `prepare` with the **Poseidon** transcript and **without** the end-of-proof check (section 2.1). It must be a named
  object of the specification (hazard H2).
* The reverse implication (`StepComplete`: every tuple satisfying 1 to 5 has a satisfying witness) is what verifier-side completeness of the
  IVC layer needs, and is what makes the pair non-vacuous: it should be a second field of the same structure, used only by the completeness
  statement.
* For pattern P2 (decider / wrap circuits) the hypothesis has the same form with: the inner key a circuit constant; `acc` *fully* collapsed
  (`asPI(acc)` = the two points); the fold possibly iterated (a tree of two-input folds, each with its own `r`).
* The key enters separately, through the main development's `KeyOf circuit vk` (decision 6). Nothing here says how the outer key was
  generated.

### 4.4 The depth-bounded recursion theorem (paper level)

Fix the IVC circuit `C` (parametric in `T`, `is_genesis`, `fmt`), a key `vk` with `KeyOf C vk`, the outer transcript hash `H_out` (Keccak) and
the inner verifier `V_in` (Poseidon transcript). Define, for a public-input vector `inst`:

    Valid_out(inst) :<=>  exists pi,  Reference.verify H_out vk inst pi = ok   and   accumulatorOk vk (encoding A) inst
    Valid_in(inst)  :<=>  exists pi,  V_in accepts (vk, inst, pi)              and   accumulatorOk vk (encoding A) inst

(`Valid_out` is `Reference.Accepts` without the calldata conjunct: "argument verifier and decider", the PCD verifier of 4.3.3.)

`Unroll_d(inst)`: there are `k <= d` and instances `inst = inst_0, inst_1, ..., inst_k` with states `s_0, ..., s_k`, all with the same first
word `vk_repr`, such that `s_{j} = T(s_{j+1}, tw_j)` for `j < k`, and **either** `is_genesis(s_k)` (a complete chain) **or** `k = d` and
`Valid_in(inst_d)` (a chain of `d` steps that ends at a state which still has a valid proof).

**Theorem E (depth-`d` IVC knowledge soundness; conditional).** Let all randomness (the adversary's coins, the oracles) be a sample `omega`.
Let `A_0` be the adversary, outputting `(inst_0, pi_0)`. Assume:

* (E1) `StepSound` for `C` (section 4.2);
* (E2) `inst_0[0] = vk.transcript_repr` on every accepting sample (checked by V1; **not** checked by `Reference.Accepts`: either add it as a
  premise or see hazard H3);
* (E3) *level-wise knowledge soundness*: there are extractors `X_0, X_1, ...` and adversaries `A_{j+1} := "run X_j on A_j; read
  (prev_inst, prev_proof) out of the extracted witness"`, with
  `Pr[ A_j's proof is accepted (by Reference.verify H_out for j = 0, by V_in for j >= 1) and X_j's output does not satisfy C ] <= eps_KS(j)`;
* (E4) *level-wise fold soundness*: `Pr[ the witness extracted at level j satisfies clause 5 with check(acc) = true but
  not (check(pa') and check(prev_acc)) ] <= eps_fold(j)`.

Then for every `d >= 1`:

    Pr[ Valid_out(inst_0)  and  not Unroll_d(inst_0) ]   <=   sum_{j=0}^{d-1} ( eps_KS(j) + eps_fold(j) ).

Proof sketch (this is the BCMS20 atomic argument of 4.3.3, made quantitative). Induction on the level. On a sample where no bad event of
levels `< d` occurs: `Valid(inst_j)` gives, by (E3), a witness satisfying `C`; by (E1), the step relation; so `s_j = T(s_{j+1}, .)`. If
`is_genesis(s_{j+1})`, stop: complete chain. Otherwise `delta(acc_j) = 0` (from `accumulatorOk`) and clause 5 give, by Lemma A and (E4),
`delta(pa') = 0` and `delta(prev_acc) = 0`; with clause 4 and (E2) (the same `vk_repr` at every level) these are "`V_in` accepts
`prev_proof` for `prev_inst` under `vk`" and `accumulatorOk vk prev_inst`: `Valid_in(inst_{j+1})`. Union bound over the bad events.

**What is proved and what is assumed.**

* The **deterministic core** ("on a sample with no bad event, `Valid` implies `Unroll_d`") is elementary and fully provable in Lean with no
  cryptographic assumption and no probability: an induction on `d` using Lemma A and `kzgAcc_check_iff`.
* (E4) for `j` such that the level-`j` adversary's sponge queries are bounded by `Q_j`: Theorem D gives `eps_fold(j) <= (Q_j + 1) * beta`,
  **if the sponge is a random oracle**. But the sponge is evaluated *inside the circuit* at these levels, so this already uses the heuristic
  below.
* (E3) at level 0 is the main development's theorem (AGM + ROM, algebraic `A_0`). **(E3) at levels `j >= 1` cannot be derived from it**, for
  two independent reasons, which should be two named assumptions:
  1. **Random oracle in a circuit.** `C` contains the inner verifier's transcript hash. In the genuine random-oracle model no fixed circuit
     computes the oracle, so "`KeyOf C vk` and `C` is satisfied implies the step relation *relative to a random oracle*" is not satisfiable:
     a theorem with that hypothesis would be **vacuously true**. The literature's way out (4.3.3, 4.3.5): the recursion theorem is stated in
     the **standard model**, the hash is a concrete function, and knowledge soundness of the argument *with that concrete hash* is the
     assumption; the random-oracle proof is evidence for it, not a derivation.
  2. **Extractor-derived adversaries are not algebraic** (4.3.7): `A_{j+1}` reads the inner proof out of an extracted witness, with no
     representation of its group elements. The AGM theorem does not cover `A_{j+1}`.
* **Extractor growth.** `cost(A_{j+1}) = g(cost(A_j))` where `g` is the overhead of one extraction; so `cost(A_d) = g^(d)(cost(A_0))`, and
  `eps_KS(j)`, `Q_j` are evaluated at that cost. With a rewinding extractor `g` is a polynomial and `g^(d)` is `poly^d`: the constant-depth
  restriction of 4.3.4. With a straight-line extractor `g(t) = t + O(|C|)` and the growth is linear in `d` (the observation of ePrint
  2023/1646, 4.3.5) — but an AGM straight-line extractor falls under point 2. Stating the theorem with explicit `eps_KS(j)`, `eps_fold(j)`
  per level, as above, keeps it exact and independent of which case holds.
* **No depth is enforced by the circuit** (section 2.3), hence the `Unroll_d` form. If the state has a height `h` with `h(T(s, .)) = h(s) + 1`,
  `h = 0` exactly at genesis, and the final verifier checks `h(state) <= d` (through `decider`), the conclusion becomes "the final state is
  reachable from a genesis state in at most `d` steps".

**Corollaries.**

* Pattern P2 (wrap + IVC): the wrap circuit's hypothesis gives, for each leaf, `Valid_in` of an IVC instance; then Theorem E with all
  levels inner. Error: the wrap level's `eps_KS + (number of folds) * eps_fold`, plus Theorem E's sum per leaf.
* `verify_final` (V1): Theorem E plus one more `eps_fold` for the verifier's own fold.
* The contract (V3): Theorem E plus the probability of A3.


### 4.3 (c) Depth-bounded IVC / PCD knowledge soundness: what the literature states

(File order note: this literature subsection was written first and sits after 4.4; the numbers are topic labels, and 4.4 cites 4.3.x.)

#### 4.3.0 What could and could not be fetched

* ePrint PDFs (`eprint.iacr.org/<y>/<n>.pdf`) and the IACR archive PDFs answer HTTP 403 behind a browser challenge; I did not go around it.
  The **abstract pages** of 2012/095, 2014/595, 2019/1021, 2020/499, 2020/1536, 2022/383, 2023/587, 2023/1646, 2025/2037 were read
  (status below: "abstract fetched").
* **BCLMS21 (ePrint 2020/1618, CRYPTO 2021) was read in full text** through chapter 3 of P. Mishra's PhD thesis (UC Berkeley, 2021,
  `https://escholarship.org/uc/item/6w88h07z`), whose chapter abstract (thesis p. 93) says the chapter was previously published as BCLMS21.
  Pages read: thesis pp. 93-96, 100-105, 122-137. That chapter also **recaps BCMS20** (atomic accumulation, the IVC construction from it, and
  its extraction invariant), which is my only fetched source for BCMS20 beyond its abstract.
* "Accumulation Without Homomorphism" (ITCS 2025, LIPIcs vol. 325, paper 23; authors from memory: Bünz, Mishra, Nguyen, Wang) was read
  through a summarising fetch of the Dagstuhl HTML (`drops.dagstuhl.de/.../LIPIcs.ITCS.2025.23.html`); the passages it returned are reported
  below as "fetched (through a summariser)".
* **Not fetched**: the bodies of BCCT12/BCCT13, BCTV14, Halo (BGH19), BCMS20, Halo Infinite. Everything said about their theorem statements
  is marked "from memory, not re-verified" unless it is a recap inside a fetched source.

All statements below are restated in my own words and notation (no verbatim reproduction).

#### 4.3.1 PCD and its knowledge soundness (BCLMS21 section 3.3.2, thesis p. 123; fetched)

* A PCD scheme is `(G, I, P, V)` for a class `F` of **compliance predicates** `phi`. A **transcript** `T` is a directed acyclic graph whose
  vertices carry local data `z_loc` and whose edges carry messages `z`; its output `o(T)` is the message on the first edge into a sink.
* A vertex `u` is `phi`-compliant when, for each outgoing edge `e`: if `u` has no incoming edge, `phi(z^(e), z_loc^(u), bot, ..., bot)`
  accepts (base case); otherwise `phi(z^(e), z_loc^(u), z^(e_1), ..., z^(e_m))` accepts on its incoming messages. `T` is compliant when all its
  vertices are.
* **Knowledge soundness** (with auxiliary input distribution `D`): for every expected-polynomial-time adversary `P~` there is an
  expected-polynomial-time extractor `E_P~` such that for **every set `Z`**,

      Pr[ phi in F  and  (pp, ai, phi, o(T), ao) in Z  and  T is phi-compliant
          | pp <- G(1^lambda); ai <- D(pp); (phi, T, ao) <- E_P~(pp, ai) ]
        >=
      Pr[ phi in F  and  (pp, ai, phi, o, ao) in Z  and  V(ivk, o, pi) = 1
          | pp <- G(1^lambda); ai <- D(pp); (phi, o, pi, ao) <- P~(pp, ai); (ipk, ivk) <- I(pp, phi) ]  -  negl(lambda).

  The quantification over `Z` and the auxiliary output `ao` are what make the definition composable (the extracted transcript is consistent
  with whatever else the adversary output). The NARK definition used with it (thesis p. 122) has the same shape, multi-instance, and is noted
  there to be stronger than usual and close to witness-extended emulation.
* **Model** (section 3.3.3, thesis p. 124; fetched): this PCD definition is in the **standard model, with no oracle**. The authors say they do
  not know how to build PCD that is secure in the random-oracle model from any standard assumption; what they prove is: a non-interactive
  argument secure in the standard (CRS) model gives a PCD scheme secure in the standard (CRS) model.

#### 4.3.2 Accumulation schemes: atomic (BCMS20) and split (BCLMS21)

* **Atomic accumulation for a predicate `Phi : X -> {0,1}`** (BCMS20, as recapped informally in BCLMS21 Definition 3.2.1, thesis p. 101;
  fetched as a recap): algorithms prover `P`, verifier `V`, decider `D`.
  * Completeness: if `D(acc) = 1` and `Phi(q) = 1`, then for `(acc*, pf*) <- P(acc, q)`: `V(q, acc, acc*, pf*) = 1` and `D(acc*) = 1`.
  * **Soundness**: for an efficiently generated old accumulator `acc`, input `q`, new accumulator `acc*` and proof `pf*`: if `D(acc*) = 1` and
    `V(q, acc, acc*, pf*) = 1` then, except with negligible probability, `Phi(q) = 1` and `D(acc) = 1`.
  * The full definition (not re-read; the recap lists what it omits) accumulates several inputs `[q_i]_{i<=n}` and several old accumulators
    `[acc_j]_{j<=m}` in one step, and has a generator `G` and an indexer `I` producing keys `(apk, avk, dk)`.
  * "Atomic" = the whole accumulator is one short string read by the verifier.
* **Split accumulation for a relation predicate `Phi : X x W -> {0,1}`** (BCLMS21 section 3.4, thesis pp. 126-127; fetched, formal):
  `AS = (G, I, P, V, D)`, `P` and `V` share a random oracle `rho`; inputs `q_i = (qx_i, qw_i)`, accumulators `acc = (acc.x, acc.w)`; `V` sees
  only the instance parts and `pf`. **Knowledge soundness**: there is an expected-polynomial-time extractor `E` such that for every
  expected-(non-uniform)-polynomial-time `P~` and auxiliary input distribution `D`, with

      rho <- U(lambda); pp <- G(1^lambda); pp_Phi <- H(1^lambda); ai <- D(1^lambda);
      (i_Phi, [qx_i], [acc_j.x], acc, pf; r) <- P~^rho(pp, pp_Phi, ai);
      ([qw_i], [acc_j.w]) <- E^{P~, rho}(pp, pp_Phi, ai, r);
      (apk, avk, dk) <- I(pp, pp_Phi, i_Phi),

  the probability of the implication

      V^rho(avk, [qx_i], [acc_j.x], acc.x, pf) = 1  and  D(dk, acc) = 1
        ==>  (for all i, Phi(pp_Phi, i_Phi, qx_i, qw_i) = 1)  and  (for all j, D(dk, (acc_j.x, acc_j.w)) = 1)

  is negligibly close to 1. Any atomic scheme is a split scheme with empty witness parts (thesis p. 102).
* **Accumulation scheme for an argument** (Definition 3.5.1, thesis p. 130; fetched): `AS` is an accumulation scheme for `ARG = (G, I, P, V)`
  when it is one for the predicate `Phi_V(pp, i, qx = (x, pi.x), qw = pi.w) := V(ivk, x, (pi.x, pi.w))` with `(ipk, ivk) = I(pp, i)`.

**How the accumulator of this repository fits**: it is the *atomic* case with `Phi = "the proof passes the verifier"`: `acc` = the pair of
partial MSMs of section 1, `V` = "recompute `prepare`, derive `r`, check `acc* = fold`" (deterministic, `pf*` empty), `D` =
`Accumulator::check`. The soundness property above, with `n = m = 1`, is exactly the "deferred-check soundness" of section 4.1; note that the
literature's property is *computational* in general, whereas for this scheme it is *statistical over the choice of `r`* (section 4.1).

#### 4.3.3 The PCD theorem and its depth restriction (BCLMS21 Theorem 3.5.3, thesis p. 130; fetched)

* **Statement.** There is a polynomial-time transformation `T` such that if `ARG` is a NARK for circuit satisfiability and `AS` is a split
  accumulation scheme for `ARG`, then `PCD = T(ARG, AS)` is a PCD scheme **for constant-depth compliance predicates**, provided the
  accumulation-verifier circuit is sublinear in the index size: there are `eps in (0,1)` and a polynomial `alpha` with
  `v*(lambda, m, N, l) = O(N^(1-eps) * alpha(lambda, m, l))`. Post-quantum security and zero knowledge carry over from `ARG` and `AS`.
* **The remark that follows the informal version** (Theorem 3 (informal), thesis p. 96; fetched): like every PCD result known at the time,
  the theorem holds in a model with a common reference string **and no oracle**; the construction uses the accumulation verifier in a
  non-black-box way, and the theorem **does not carry over to the random-oracle model**. Figure 3.1 (thesis p. 100) draws this as a separate
  step (a box for the instantiation of the random oracle) between the random-oracle-model results (the NARK and its accumulation scheme)
  and the oracle-free PCD theorem; the text applies the PCD theorem after "heuristically instantiating the random oracle" (the one phrase
  quoted in this report, BCLMS21, thesis p. 96).
* **Recursion circuit** (section 3.5.1, thesis p. 131; fetched), in the paper's notation:

      R_{V,phi}( (avk, z, acc.x) ; (z_loc, [z_i, pi_i.x, acc_i.x]_{i<=m}, pf) ):
        1. phi(z, z_loc, z_1, ..., z_m) accepts;
        2. if some z_i != bot:  V(avk, [qx_i]_{i<=m}, [acc_i.x]_{i<=m}, acc.x, pf) = 1,
           where qx_i := ((avk, z_i, acc_i.x), pi_i.x).

  PCD verifier: accept `(pi, acc)` for `z` iff the NARK verifier accepts `pi` for the instance `(avk, z, acc.x)` **and** the decider accepts
  `acc`. The instance shape `(avk, z, acc.x)` is the `(vk_repr, state, acc)` of `IvcInstance` (section 2), and "NARK verifier and decider"
  is the two-check verdict of `Reference.Accepts` (section 3).
* **The atomic IVC special case** (recap of BCMS20, thesis pp. 103-105 and Figure 3.2; fetched as a recap): the step circuit is

      R( (avk, z_{i+1}, acc_{i+1}) ; (z_i, pi_i, acc_i, pf_{i+1}) ):
        z_{i+1} = F(z_i);   q_i := ((avk, z_i, acc_i), pi_i);   ACC.V(avk, q_i, acc_i, acc_{i+1}, pf_{i+1}) = 1,

  and the maintained invariant is: if `acc_i` is accepted by the decider and `pi_i` is a valid proof, the computation is correct up to step
  `i`. With atomic accumulation the extraction invariant ("the `i`-th extractor outputs `(z_i, pi_i, acc_i)` with `pi_i` valid, `acc_i`
  accepted by the decider and `F^(T-i)(z_i) = z_T`") is maintained by the **knowledge soundness of the SNARK** (to go from the `(i+1)`-th
  extractor to the `i`-th) and the **soundness (not knowledge soundness) of the accumulation scheme**. This is the pattern the theorem of
  section 4.4 follows.

#### 4.3.4 Why the depth is constant: extractor growth (BCLMS21 section 3.5.3, thesis pp. 133-134; fetched)

* The extractor is built **one layer at a time**: `E_0` runs the adversary and outputs a one-node tree. Given `E_{j-1}` (which outputs a tree
  of depth `j`): (1) define a NARK prover `P_j` that runs `E_{j-1}` and outputs the instances and proofs of the deepest layer; (2) take the
  NARK extractor of `P_j`; (3) define an accumulation prover that runs that extractor and outputs the layer's accumulation instances; (4) take
  its accumulation extractor; (5) `E_j` runs it and adds one layer to the tree. The final extractor is `E_{d(phi)}`.
* **Running time** (thesis p. 134): `E_j` runs in expected time polynomial in the expected running time of `E_{j-1}`; therefore `E_{d(phi)}`
  is expected polynomial time **when `d(phi)` is a constant**. Nothing better is claimed: the time bound is a `d`-fold composition of
  polynomials (`t -> t^c` iterated `d` times gives `t^(c^d)`).
* **Correctness**: by induction on `j`, each layer loses `negl(lambda)`; the output is compliant with probability `mu - negl(lambda)` when the
  adversary succeeds with probability `mu`.
* Remark 3.2.3 (thesis p. 104): the PCD proof extracts a whole layer at a time, hence needs *multi-instance* extraction; **for IVC each layer
  has one node and single-instance extraction suffices.**
* ITCS 2025 "Accumulation Without Homomorphism", Remark 3 (fetched through a summariser): the PCD extractor's size grows exponentially in
  the depth of the computation; and even with ordinary (unbounded) accumulation, BCLMS21 only obtains constant-depth PCD. The same paper
  defines *bounded-depth* accumulation (knowledge soundness with a maximum depth and a family of deciders `D_s`) and obtains PCD for graphs
  of an a-priori bounded depth `O(1)`.

#### 4.3.5 The random-oracle-in-circuit heuristic, as the papers phrase it

* BCLMS21 (fetched, see 4.3.3): the PCD theorem is oracle-free; random-oracle-model components are plugged in through the
  random-oracle heuristic (chapter abstract, thesis p. 93, paraphrased).
* Halo Infinite, ePrint 2020/1536, abstract (fetched): says the Halo construction was heuristic because it makes non-black-box use of a
  concrete instantiation of the Fiat-Shamir transform, and that PCD is built, heuristically (its word), from any homomorphic polynomial commitment.
* BCMS20, ePrint 2020/499, abstract (fetched): says Halo (BGH19) omitted details of its approach and did not prove a security property;
  BCMS20 defines accumulation schemes for non-interactive arguments and shows they suffice for PCD even without a sublinear-time verifier.
* Chen, Chiesa, Spooner, "On Succinct Non-Interactive Arguments in Relativized Worlds", ePrint 2022/383 (EUROCRYPT 2022), abstract
  (fetched): transparent SNARKs are known only in the random-oracle model, and in recursive composition the oracle has to be heuristically
  instantiated and used non-black-box; they give a *low-degree random oracle model* in which SNARKs exist for computations that query the
  oracle, hence PCD without the heuristic (in that model).
* Chen, Chiesa, Gur, O'Connor, Spooner, "Proof-Carrying Data from Arithmetized Random Oracles", ePrint 2023/587 (EUROCRYPT 2023), abstract
  (fetched): PCD in an *arithmetized random oracle model*, **for arbitrary-depth compliance predicates**, built from an accumulation scheme
  for oracle queries.
* Chiesa, Guan, Samocha, Yogev, "Security Bounds for Proof-Carrying Data from Straightline Extractors", ePrint 2023/1646 (TCC 2024),
  abstract (fetched): known analyses of recursive composition incur expensive blow-ups; their main result is that PCD obtained from SNARKs
  with **straightline knowledge soundness** has essentially the same security as the SNARK, with a security analysis that uses the SNARK's
  oracle as a black box. (Body not read: I do not know which oracle models they cover, nor whether a pairing/AGM-based SNARK fits.)
* Abdolmaleki, Campanelli, Dao, Khoshakhlagh, "On the Simulation-Extractability of Proof-Carrying Data", ePrint 2025/2037 (PKC 2026),
  abstract (fetched): simulation extractability of PCD from a SNARK, and from a NARK with split accumulation. Not needed here (zero
  knowledge is out of scope).

#### 4.3.6 Older results, from memory (not re-verified)

* **BCCT12/13** (ePrint 2012/095, STOC 2013; abstract fetched): the abstract says recursive composition of a SNARK gives a weak PCD system, for
  *shallow* distributed computations, which the PCD framework then bootstraps. From memory: the SNARK-to-PCD theorem is for **constant-depth**
  compliance predicates, for the same reason as 4.3.4 (one nested extractor per level), and polynomially long *path* computations (IVC) are
  then obtained by a depth-reduction step (a proof tree of constant depth and polynomial fan-in) under collision-resistant hashing.
* **BCTV14** (ePrint 2014/595, CRYPTO 2014; abstract fetched): first practical recursive composition, with pairing-based preprocessing
  zk-SNARKs on a cycle of elliptic curves, following BCCT13 and Valiant. From memory: no random oracle is involved (the SNARK is in the CRS
  model under knowledge assumptions), so there is no oracle-instantiation heuristic, but the proved PCD security is still the constant-depth
  one and deeper use is an assumption.
* **Halo** (ePrint 2019/1021; abstract fetched): the abstract claims the first practical recursive composition without trusted setup, from
  the discrete-log assumption on cycles of ordinary curves. From memory: it contains no accumulation-scheme definition and no PCD theorem
  (consistent with what BCMS20's abstract says about it).
* **BCMS20** (body not fetched). From memory: (i) the PCD theorem has the same form as 4.3.3 with a SNARK and an atomic accumulation scheme
  and the same constant-depth restriction; (ii) it gives accumulation schemes for two polynomial commitments, one from discrete logarithms in
  the random-oracle model (`PC_DL`) and one pairing-based KZG-style (`PC_AGM`), the latter with an accumulator that is a pair of `G1`
  elements standing for a deferred pairing check and an accumulation verifier that takes a random linear combination with a
  random-oracle challenge: the same mechanism as section 1.4 here; (iii) its zero-finding-game lemma bounds the probability that an
  oracle-derived challenge hits a zero of a committed polynomial. I could not re-check (ii) and (iii).

#### 4.3.7 PCD in the algebraic group model

**I found no paper that proves knowledge soundness of PCD or IVC in the algebraic group model**, with or without a random oracle. (Searches
run: one targeted web search plus the abstracts above; this is not an exhaustive survey.) What I found instead: results that remove the
oracle heuristic by changing the oracle model (2022/383, 2023/587) and a result on straightline extractors in oracle models (2023/1646).

The obstacle, in my own words (my analysis, not a citation): an AGM extractor needs, for every group element the adversary outputs, its
representation over the group elements it received. In the layered extraction of 4.3.4, the level-`j` "adversary" is the level-`(j-1)`
extractor, and the inner proof it outputs is read out of an extracted *witness*, where the inner proof's group elements are stored as field
limbs with no representation attached. So the AGM theorem for a single proof does not by itself apply to the level-`j` adversary for
`j >= 1`. Consequence for the plan: see section 4.4 (the recursion theorem must take knowledge soundness *for extractor-derived adversaries*
as a hypothesis; it cannot be discharged from the AGM theorem of the main development).

---

## 5. Proposed Lean 4 statements

**Status: none of this was compiled** (the rules of this task forbid running `lake`). Names taken from the tree are exact and were read at
the cited lines: `AccMsm`, `AccMsm.eval`, `AccMsm.evalChecked`, `AccMsm.accumulateWithR`, `AccMsm.collapse`, `KzgAcc`, `KzgAcc.check`,
`KzgAcc.accumulate`, `KzgAcc.collapse`, `KzgAcc.trivial`, `KzgAcc.fromDualMsm`, `KzgAcc.asPublicInput` (`Reference/Exec/Accumulator.lean`);
`truncate`, `powers`, `truncatedPowers` (`Reference/Exec/Arith.lean:319-344`); `gsmul`, `msmSpecific` (`Reference/Exec/Kzg/Msm.lean:68,86`);
`rustPairingCheck`, `selfVkFixedBases`, `CollapsedShape`, `readAcc`, `accumulatorOk`, `kzgAcc_check_iff`
(`Reference/AccumulatorVerdict.lean`); `pairingDefect`, `rustPairingCheck_iff_defect` (`Spec/Exclusions.lean:433-439`); `verify`
(`Reference/Verdict.lean:88-94`); `Fr p := ZMod p` (`Reference/Common/Curve.lean:46`); `AdmissiblePairing.e`, a `ZMod p`-bilinear map on the
`Additive` groups (`Curve.lean:51-58`). Names marked *(new)* do not exist. `Circuit`, `Circuit.Satisfied`, `KeyOf` stand for whatever the
main development defines (decision 6) and are placeholders.

**Starting point.** A search for `fromDualMsm`, `KzgAcc.accumulate`, `accumulateWithR`, `KzgAcc.collapse`, `AccMsm.collapse`,
`KzgAcc.trivial` outside `Reference/Exec/Accumulator.lean` returns nothing: **no existing Lean theorem mentions these functions**. All of 5.1
is new work. `ArkLib` and `VCVio` contain no accumulation-scheme, PCD or IVC definition (the only hit for those words in ArkLib is a
comment at `ArkLib/OracleReduction/Basic.lean:56`); the interface of 5.4 has to be defined locally. Usable library names:
`OracleComp` and `IsTotalQueryBound` (`VCVio/OracleComp/QueryTracking/QueryBound/Basic.lean:720`); ArkLib's `knowledgeSoundness`
(`ArkLib/OracleReduction/Security/Basic.lean:353`, `:551`).

Common context for all snippets:

```lean
namespace Midfall.Reference
open Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
```

### 5.1 Algebra of the ported functions (unconditional)

```lean
/-- *(new)* As many bases as scalars. Rust asserts it at construction (`Msm::new`, msm.rs:88);
    a Lean structure literal does not, and `AccMsm.eval` zips, so every evaluation lemma needs it.
    `evalChecked` tests it (Accumulator.lean:541). -/
def AccMsm.WellSized {F : Type} (m : AccMsm F G₁) : Prop :=
  m.bases.size = m.scalars.size

/-- *(new)* Both sides are well sized. -/
def KzgAcc.WellSized {F : Type} (a : KzgAcc F G₁ G₂ Gₜ) : Prop :=
  a.lhs.WellSized ∧ a.rhs.WellSized

/-- *(new)* Every fixed-base name of the accumulator is in the map (no "Base not provided" panic,
    msm.rs:153). -/
def KzgAcc.NamesIn {F : Type} (fb : Array (String × G₁)) (a : KzgAcc F G₁ G₂ Gₜ) : Prop :=
  ∀ e ∈ a.lhs.fixedBaseScalars.toList ++ a.rhs.fixedBaseScalars.toList,
    (fb.findIdx? (fun b => b.1 == e.1)).isSome = true

/-- *(new)* **`self + r * other` evaluates to `eval self + r * eval other`** (msm.rs:163-181).
    Reading: folding two MSMs and then evaluating is evaluating and then folding.
    Proof sketch: unfold `eval`; the variable part is `msmSpecific` over an append, which splits
    because the sizes agree; `msmSpecific (s.map (· * r)) b = gsmul r (msmSpecific s b)`; the fixed
    part by induction on `other.fixedBaseScalars` with a lemma
    `eval-fixed (accMapInsertAdd m k v) = eval-fixed m * gsmul v (lookupFixedBase fb k)`
    (true with or without an existing key, and with duplicate keys). -/
theorem AccMsm.eval_accumulateWithR (m o : AccMsm (Fr p) G₁) (r : Fr p)
    (fb : Array (String × G₁)) (hm : m.WellSized) (ho : o.WellSized) :
    (m.accumulateWithR o r).eval fb = m.eval fb * gsmul r (o.eval fb) := by
  sorry -- sketch above

/-- *(new)* `collapse` does not change the value (msm.rs:126-137). Needs `1 ≠ 0` in `Fr p`
    (`msmSpecific` drops zero scalars) and `WellSized`. -/
theorem AccMsm.eval_collapse (m : AccMsm (Fr p) G₁) (fb : Array (String × G₁))
    (hm : m.WellSized) : m.collapse.eval fb = m.eval fb := by
  sorry

/-- *(new)* **The pairing defect of an accumulator**: `e(L, [τ]₂) + e(R, n_g2)` in the additive
    target, for `(L, R)` its two evaluated sides. `check` is "the defect is zero". -/
def KzgAcc.defect (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Additive Gₜ :=
  pairingDefect params (a.lhs.eval fb) (a.rhs.eval fb)

/-- *(new)* Rust's `Accumulator::check` accepts exactly when the defect is zero, on accumulators
    that cannot panic. Proof: `kzgAcc_check_iff`, `evalChecked_of`, `rustPairingCheck_iff_defect`. -/
theorem KzgAcc.check_iff_defect (a : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (hs : a.WellSized) (hn : a.NamesIn fb) :
    a.check params fb = .ok true ↔ a.defect params fb = 0 := by
  sorry

/-- *(new)* The weight of the `i`-th input of a fold (accumulator.rs:228-230): `r^i`, truncated
    under `truncated-challenges`. Each power is truncated separately. -/
def foldWeight (F : Features) (numBits : Nat) (r : Fr p) (i : Nat) : Fr p :=
  if F.truncatedChallenges then truncate numBits (r ^ i) else r ^ i

/-- *(new)* **Lemma A: the defect of a fold is the weighted sum of the defects**, first input
    with weight one.
    Proof sketch: `powers r n = (List.range n).map (r ^ ·)`; induction over the `foldl` of
    `KzgAcc.accumulate` with `AccMsm.eval_accumulateWithR` on both sides; bilinearity of `P.e`. -/
theorem KzgAcc.defect_accumulate (F : Features) (numBits : Nat) (r : Fr p)
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)) (out : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (hs : ∀ a ∈ accs.toList, a.WellSized)
    (h : KzgAcc.accumulate F numBits r accs = .ok out) :
    out.WellSized ∧
    out.defect params fb =
      ∑ i : Fin accs.size,
        (if i.val = 0 then (1 : Fr p) else foldWeight F numBits r i.val) •
          (accs[i]).defect params fb := by
  sorry

/-- *(new)* Lemma A for two inputs, the only arity compiled with `truncated-challenges`. -/
theorem KzgAcc.defect_accumulate_two (F : Features) (numBits : Nat) (r : Fr p)
    (a₀ a₁ out : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (h₀ : a₀.WellSized) (h₁ : a₁.WellSized)
    (h : KzgAcc.accumulate F numBits r #[a₀, a₁] = .ok out) :
    out.defect params fb =
      a₀.defect params fb + foldWeight F numBits r 1 • a₁.defect params fb := by
  sorry

/-- *(new)* `collapse` keeps the defect. -/
theorem KzgAcc.defect_collapse (a : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁)) (hs : a.WellSized) :
    a.collapse.defect params fb = a.defect params fb := by
  sorry

/-- *(new)* **Non-vacuity anchor**: the trivial accumulator passes the check, whatever the bases
    (accumulator.rs:175-188). Without it "every accepted accumulator ..." could be about nothing. -/
theorem KzgAcc.check_trivial (names : Array String)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (hn : ∀ n ∈ names.toList, (fb.findIdx? (fun b => b.1 == n)).isSome = true) :
    (KzgAcc.trivial (p := p) (G₂ := G₂) (Gₜ := Gₜ) names).check params fb = .ok true := by
  sorry

/-- *(new)* **`from_dual_msm` keeps the two values**, when it does not panic and no verifying-key
    label occurs twice on a side. The second hypothesis is necessary: `accMapInsert` overwrites
    (accumulator.rs:106, :111, :115), so a repeated label would drop a term (hazard H6).
    `FixedLabelsDistinct` *(new)*: the `.fixed i`, `.permutation i` and `.custom "-G"` labels of each
    side of `DualMSM.split d` are pairwise distinct. `sideValue` stands for the port's evaluation
    of an `MSMKZG` (name to be matched in `Exec/Kzg/Msm.lean`). -/
theorem KzgAcc.eval_fromDualMsm (d : DualMSM (Fr p) G₁ G₂ Gₜ) (pre : String)
    (fb : Array (String × G₁)) (a : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (hd : FixedLabelsDistinct d)
    (h : KzgAcc.fromDualMsm d pre fb = .ok a) :
    a.WellSized ∧ a.NamesIn fb ∧
    a.lhs.eval fb = sideValue (DualMSM.split d).1 ∧
    a.rhs.eval fb = sideValue (DualMSM.split d).2 := by
  sorry
```

### 5.2 Lemma C: the bad sets (unconditional)

```lean
/-- *(new)* **Two-input bad set**: if one of two defects is non-zero, at most one weight makes
    their combination vanish. Only uses that `Additive Gₜ` is a module over the field `ZMod p`.
    Proof: two solutions `t ≠ t'` give `(t - t') • δ₁ = 0`, so `δ₁ = 0`, then `δ₀ = 0`. -/
theorem fold_two_bad_card_le_one (δ₀ δ₁ : Additive Gₜ) (h : δ₀ ≠ 0 ∨ δ₁ ≠ 0) :
    (Finset.univ.filter (fun t : Fr p => δ₀ + t • δ₁ = 0)).card ≤ 1 := by
  sorry

/-- *(new)* Number of bits `truncate` keeps: 128 for a 255-bit field. -/
def truncBits (numBits : Nat) : Nat := 8 * divCeil (divCeil numBits 8) 2

/-- *(new)* **Truncation fibre**: at most `⌊p / 2^k⌋ + 1` scalars truncate to a given value.
    Proof: `truncate numBits r = ((r.val % 2^k : ℕ) : Fr p)` (from `frToRepr` being the
    little-endian representation of `r.val`), the cast is injective below `2^k ≤ p`, and a residue
    class modulo `2^k` meets `[0, p)` in at most `⌊(p-1) / 2^k⌋ + 1` points. -/
theorem truncate_fiber_card (numBits : Nat) (hk : 2 ^ truncBits numBits ≤ p) (t : Fr p) :
    (Finset.univ.filter (fun r : Fr p => truncate numBits r = t)).card
      ≤ p / 2 ^ truncBits numBits + 1 := by
  sorry

/-- *(new)* The per-challenge bound `β · p` of Theorem D, two inputs. -/
def foldBadBound (p : ℕ) (F : Features) (numBits : Nat) : Nat :=
  if F.truncatedChallenges then p / 2 ^ truncBits numBits + 1 else 1

/-- *(new)* **Deferred-check soundness, counting form, two inputs.** For two accumulators that
    do not both pass, at most `foldBadBound` challenges `r` make their fold pass.
    Reading: over a uniform `r`, the fold of a failing pair passes with probability at most
    `foldBadBound / p` (about `2^-128` with truncation, `1/p` without).
    Not vacuous: `hbad` holds for any pair with a non-zero defect, and the conclusion is a bound
    on a set that can be non-empty (it is a singleton for a suitable pair).
    Proof: `defect_accumulate_two`, `check_iff_defect`, `fold_two_bad_card_le_one`,
    `truncate_fiber_card` (a fibre over the single bad weight). -/
theorem deferredCheck_two_card (F : Features) (numBits : Nat)
    (hk : 2 ^ truncBits numBits ≤ p)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (a₀ a₁ : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (h₀ : a₀.WellSized) (h₁ : a₁.WellSized) (n₀ : a₀.NamesIn fb) (n₁ : a₁.NamesIn fb)
    (hbad : ¬ (a₀.check params fb = .ok true ∧ a₁.check params fb = .ok true)) :
    (Finset.univ.filter (fun r : Fr p =>
        ∃ out, KzgAcc.accumulate F numBits r #[a₀, a₁] = .ok out ∧
          out.check params fb = .ok true)).card
      ≤ foldBadBound p F numBits := by
  sorry

/-- *(new)* **Full powers, any arity** (Schwartz-Zippel in one variable, coefficients in a
    one-dimensional space). Only for `F.truncatedChallenges = false`. No truncated analogue is
    proposed for more than two inputs (section 4.1). -/
theorem fold_full_bad_card (n : ℕ) (δ : Fin n → Additive Gₜ) (h : ∃ i, δ i ≠ 0) :
    (Finset.univ.filter (fun r : Fr p => ∑ i : Fin n, (r ^ (i : ℕ)) • δ i = 0)).card
      ≤ n - 1 := by
  sorry

/-- *(new)* The easy direction (Lemma B), any arity, any weights: if every input passes, the
    fold passes. This is the accumulator's verifier-side completeness. -/
theorem accumulate_check_of_all (F : Features) (numBits : Nat) (r : Fr p)
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)) (out : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (hs : ∀ a ∈ accs.toList, a.WellSized) (hn : ∀ a ∈ accs.toList, a.NamesIn fb)
    (hall : ∀ a ∈ accs.toList, a.check params fb = .ok true)
    (h : KzgAcc.accumulate F numBits r accs = .ok out) :
    out.check params fb = .ok true := by
  sorry
```

### 5.3 Theorem D in the random-oracle model

The sponge is not ported (`KzgAcc.accumulate` takes `r`). The probabilistic statement should be written with the same oracle machinery as
the Fiat-Shamir layer of the main development (another report's topic); its shape:

```lean
/-- *(new, schematic)* **Deferred-check soundness in the random-oracle model.**
    `spongeSpec` : the oracle `Array (Fr p) → Fr p`, uniform.  `shape` : a fixed shape (sizes and
    names) on which `encode` (the concatenated `as_public_input`) is injective.
    The adversary makes at most `Q` queries and outputs two accumulators of that shape; the
    experiment then derives `r` from the oracle and folds.
    Reading: except with probability `(Q + 1) · foldBadBound / p`, if the fold passes the check
    then both inputs pass it.
    Proof: lazy sampling; at each fresh query whose input decodes to a failing pair, the answer
    lands in the bad set with probability `≤ foldBadBound / p` (`deferredCheck_two_card`); union
    bound over `Q + 1` queries. No group-model or hardness assumption. -/
theorem deferredCheck_two_rom
    (F : Features) (numBits : Nat) (hk : 2 ^ truncBits numBits ≤ p)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (shape : AccShape) (henc : Function.Injective (encodePair (p := p) (G₁ := G₁) shape))
    (A : OracleComp (spongeSpec p) (AccOfShape p G₁ shape × AccOfShape p G₁ shape))
    (Q : ℕ) (hQ : IsTotalQueryBound A Q) :
    Pr[ foldPassesButAnInputFails F numBits params fb | deferredCheckGame A ]
      ≤ ((Q + 1) * foldBadBound p F numBits : ℝ≥0∞) / p := by
  sorry
```

`AccShape`, `AccOfShape`, `encodePair`, `spongeSpec`, `deferredCheckGame`, `foldPassesButAnInputFails` and the `Pr[...]` notation are
placeholders; I did not check how `VCVio` writes the probability of an event, only that `OracleComp` and `IsTotalQueryBound` exist.

### 5.4 An abstract accumulation interface matching the Reference functions

```lean
/-- *(new)* **An atomic accumulation scheme with deterministic verification**, the shape of
    BCMS20 specialised to what the Rust does: no accumulation proof, the "accumulation verifier"
    is recomputation.

    * `Acc`      : accumulators of a fixed shape (for the instance: well sized, names in `fb`).
    * `decide`   : the decider, `Accumulator::check`.
    * `fold r a b` : `a + w(r) · b` (`collapse ∘ accumulate #[a, b]`).
    * `bad a b`  : the challenges on which the fold of `a` and `b` can pass although one fails.

    The three laws are Lemma B, Lemma C and the size of the bad set; `trivial` and
    `trivial_decide` make the interface inhabited by an accepted accumulator. -/
structure AccScheme (Acc Chal : Type) [Fintype Chal] where
  decide : Acc → Prop
  fold : Chal → Acc → Acc → Acc
  bad : Acc → Acc → Finset Chal
  badBound : ℕ
  trivial : Acc
  trivial_decide : decide trivial
  fold_complete : ∀ r a b, decide a → decide b → decide (fold r a b)
  fold_sound : ∀ r a b, r ∉ bad a b → decide (fold r a b) → decide a ∧ decide b
  bad_card : ∀ a b, (bad a b).card ≤ badBound

/-- *(new)* The instance for the Reference accumulator. `Acc` is the subtype of accumulators
    that are well sized with names in `fb`; `decide a := a.1.check params fb = .ok true`;
    `fold r a b := (accumulate F numBits r #[a, b]).collapse` (total on the subtype: two inputs
    never hit the empty-slice panic); `bad a b` := `∅` when both defects are zero, otherwise the
    `r` with `a.defect + foldWeight r 1 • b.defect = 0`;
    `badBound := foldBadBound p F numBits`. Laws: 5.1 and 5.2. -/
def kzgAccScheme (F : Features) (numBits : Nat) (hk : 2 ^ truncBits numBits ≤ p)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁)) :
    AccScheme {a : KzgAcc (Fr p) G₁ G₂ Gₜ // a.WellSized ∧ a.NamesIn fb} (Fr p) :=
  sorry
```

### 5.5 Hypothesis (b) as a structure

```lean
/-- *(new)* **An IVC application**: the user traits of `aggregation/src/ivc/mod.rs`
    (`IvcState`, `IvcTransition`, `IvcIO`). -/
structure IvcApp (p : ℕ) where
  State : Type
  TWit : Type
  /-- the transition `T` -/
  step : State → TWit → State
  /-- `IvcState::is_genesis` -/
  isGenesis : State → Prop
  /-- `IvcState::decider` -/
  decider : State → Prop
  /-- `format_public_input` -/
  fmt : State → Array (Fr p)
  fmtSize : ℕ
  fmt_size : ∀ s, (fmt s).size = fmtSize
  /-- The public encoding determines the state. User code in Rust: nothing enforces it there.
      Without it the theorems are about the encoded state only. -/
  fmt_inj : Function.Injective fmt

/-- *(new)* **The inner verifier**: `prepare` with the Poseidon transcript, up to the two
    evaluated sides of the deferred pairing; no end-of-proof check, as in the circuit. It is a
    parameter because the Poseidon transcript is not ported and is not an instance of
    `Hash := Bytes → H256` (hazard H2). -/
structure InnerVerifier (p : ℕ) (G₁ : Type) where
  sides : VerifyingKey (Fr p) G₁ → Array (Fr p) → Bytes → Option (G₁ × G₁)

/-- *(new)* The inner verifier accepts `π` for `inst`: it yields two sides that satisfy Rust's
    pairing equation. -/
def InnerVerifier.AcceptsProof (V : InnerVerifier p G₁) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) : Prop :=
  ∃ L R, V.sides vk inst π = some (L, R) ∧ rustPairingCheck (Gₜ := Gₜ) params L R

/-- *(new)* What one satisfied instance of the step circuit decomposes into. -/
structure StepData (app : IvcApp p) (G₁ G₂ Gₜ : Type) where
  vkRepr : Fr p
  state : app.State
  acc : KzgAcc (Fr p) G₁ G₂ Gₜ
  prevState : app.State
  tw : app.TWit
  prevAcc : KzgAcc (Fr p) G₁ G₂ Gₜ
  prevProof : Bytes
  /-- the previous proof's own accumulator, already scaled by the genesis bit -/
  pa : KzgAcc (Fr p) G₁ G₂ Gₜ

/-- *(new)* The public inputs of an IVC instance: `format_instance`, circuit.rs:125-131. -/
def ivcInst (app : IvcApp p) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (vkRepr : Fr p) (s : app.State) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Array (Fr p) :=
  #[vkRepr] ++ app.fmt s ++ (KzgAcc.asPublicInput enc codec a).map wordFr

/-- *(new)* **The step relation** (R1)-(R6) of section 2.3, soundness direction, for the data
    `d` and the public inputs `inst`. `sponge` is the Poseidon sponge (a parameter). -/
structure StepRel (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : Nat) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (d : StepData app G₁ G₂ Gₜ) : Prop where
  inst_eq : inst = ivcInst app enc codec d.vkRepr d.state d.acc
  acc_shape : CollapsedShape (selfVkFixedBaseNames (P := P) vk) d.acc
  step_eq : d.state = app.step d.prevState d.tw
  prev_shape : CollapsedShape (selfVkFixedBaseNames (P := P) vk) d.prevAcc
  pa_sized : d.pa.WellSized ∧ d.pa.NamesIn (selfVkFixedBases (P := P) vk)
  /-- at genesis the proof part is zero; otherwise it is the inner verifier's deferred pairing -/
  pa_value :
    (app.isGenesis d.prevState ∧
        d.pa.lhs.eval (selfVkFixedBases (P := P) vk) = 1 ∧
        d.pa.rhs.eval (selfVkFixedBases (P := P) vk) = 1) ∨
    (¬ app.isGenesis d.prevState ∧
        (d.vkRepr = vk.transcriptRepr →
          V.sides vk (ivcInst app enc codec d.vkRepr d.prevState d.prevAcc) d.prevProof =
            some (d.pa.lhs.eval (selfVkFixedBases (P := P) vk),
                  d.pa.rhs.eval (selfVkFixedBases (P := P) vk))))
  /-- the fold, with the sponge of the two public-input encodings as challenge -/
  fold_eq :
    KzgAcc.accumulate F numBits
        (sponge (((KzgAcc.asPublicInput enc codec d.pa) ++
                  (KzgAcc.asPublicInput enc codec d.prevAcc)).map wordFr))
        #[d.pa, d.prevAcc] = .ok (uncollapsed d) ∧ d.acc = (uncollapsed d).collapse

/-- *(new)* **Hypothesis (b): the step circuit enforces the step relation.** One named
    assumption about the abstract circuit `C`; the in-circuit verifier is not formalised.
    `decode` is the witness layout. `complete` is used only by verifier-side completeness and
    shows the hypothesis is not asking for an empty circuit. -/
structure IvcCircuitSpec (app : IvcApp p) (V : InnerVerifier p G₁)
    (sponge : Array (Fr p) → Fr p) (F : Features) (numBits : Nat)
    (enc : AccumulatorEncoding) (codec : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) where
  decode : C.Witness → StepData app G₁ G₂ Gₜ
  sound : ∀ inst w, C.Satisfied inst w →
    StepRel app V sponge F numBits enc codec vk inst (decode w)
  complete : ∀ inst d, StepRel app V sponge F numBits enc codec vk inst d →
    ∃ w, C.Satisfied inst w ∧ decode w = d
```

(`uncollapsed d` is shorthand for an extra field holding the fold before `collapse`; written this way to keep the snippet short.
`pa_value`'s second disjunct is guarded by `d.vkRepr = vk.transcriptRepr`: see hazard H3 for the alternative.)

### 5.6 The recursion theorem

```lean
/-- *(new)* An instance is valid for the inner verifier: some proof is accepted and the
    accumulator in the instance passes Rust's check ("argument verifier and decider"). -/
def ValidIn (V : InnerVerifier p G₁) (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (inst : Array (Fr p)) : Prop :=
  (∃ π, V.AcceptsProof (Gₜ := Gₜ) params vk inst π) ∧ accumulatorOk E params vk (some enc) inst

/-- *(new)* **`Unroll d s`**: `s` is at most `d` transitions after a genesis state, or exactly
    `d` transitions after a state for which a valid inner instance still exists.
    The circuit has no depth counter (section 2.3), hence the second alternative. -/
inductive Unroll (app : IvcApp p) (StillValid : app.State → Prop) : ℕ → app.State → Prop
  | genesis {d s s₀ tw} : app.isGenesis s₀ → s = app.step s₀ tw → Unroll app StillValid (d + 1) s
  | stop {s} : StillValid s → Unroll app StillValid 0 s
  | step {d s s' tw} : s = app.step s' tw → Unroll app StillValid d s' →
      Unroll app StillValid (d + 1) s

/-- *(new)* The fold challenge of a decomposed step is bad: one of the two folded accumulators
    fails the check although their fold passes. -/
def BadFold (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (d : StepData app G₁ G₂ Gₜ) : Prop :=
  d.acc.check params (selfVkFixedBases (P := P) vk) = .ok true ∧
  ¬ (d.pa.check params (selfVkFixedBases (P := P) vk) = .ok true ∧
     d.prevAcc.check params (selfVkFixedBases (P := P) vk) = .ok true)

/-- *(new)* **Deterministic core of the recursion theorem.**
    `Good k inst π` is any predicate ("no bad event on this sample, `k` levels still to unroll")
    such that a good accepted pair with `k + 1` levels to go has a satisfying witness whose fold
    is not bad and whose previous instance and proof are good with `k` levels to go.
    Statement: a good accepted pair whose first word is the key's `transcriptRepr`, with a
    passing accumulator, unrolls `d` levels. The proof is tracked (not existentially quantified)
    because the bad events of the probabilistic theorem are about specific proofs.
    Proof: induction on `d`. `d = 0`: `Unroll.stop`. Step: the witness and `S.sound` give the
    step relation; if the previous state is genesis, `Unroll.genesis`; otherwise
    `KzgAcc.defect_collapse`, `defect_accumulate_two`, `check_iff_defect` and "not bad" give that
    `pa` and `prevAcc` pass the check; `pa_value` turns the first into `V.AcceptsProof` for the
    previous instance, `accumulatorOk_asPublicInput_iff` (AccumulatorVerdict.lean:1415-1424) turns
    the second into `accumulatorOk` of the previous instance; apply the induction hypothesis.
    No probability and no cryptographic assumption. -/
theorem ivc_unroll_core
    (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : Nat) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (E : VerifierEnv p G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (S : IvcCircuitSpec app V sponge F numBits enc codec vk C)
    (Good : ℕ → Array (Fr p) → Bytes → Prop)
    (hwit : ∀ k inst π, Good (k + 1) inst π →
      V.AcceptsProof (Gₜ := Gₜ) params vk inst π →
      accumulatorOk E params vk (some enc) inst →
      ∃ w, C.Satisfied inst w ∧ ¬ BadFold params vk (S.decode w) ∧
        Good k
          (ivcInst app enc codec (S.decode w).vkRepr (S.decode w).prevState (S.decode w).prevAcc)
          (S.decode w).prevProof) :
    ∀ (d : ℕ) (s : app.State) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (π : Bytes),
      Good d (ivcInst app enc codec vk.transcriptRepr s a) π →
      V.AcceptsProof (Gₜ := Gₜ) params vk (ivcInst app enc codec vk.transcriptRepr s a) π →
      accumulatorOk E params vk (some enc) (ivcInst app enc codec vk.transcriptRepr s a) →
      Unroll app
        (fun s' => ∃ a', ValidIn V E params vk enc (ivcInst app enc codec vk.transcriptRepr s' a'))
        d s := by
  sorry -- induction on d, as in the docstring

/-- *(new)* **Theorem E: depth-bounded IVC knowledge soundness, with every assumption a
    hypothesis.**
    `Ω` carries all randomness. Level `j`'s adversary outputs `(instAt j ω, proofAt j ω)`, its
    extractor outputs `witAt j ω`; level `j + 1`'s adversary is "read the previous instance and
    proof out of the level-`j` witness" (`hchain`).

    * `hKS0`  : knowledge soundness of `Reference.verify` for the outer hash: the main theorem.
    * `hKS`   : the same for the inner verifier at levels `1 ≤ j < d`. **This is the heuristic
                assumption** (random oracle instantiated inside the circuit; extractor-derived
                adversaries), stated as a bound on given random variables: nothing is claimed
                about how such extractors are obtained.
    * `hFold` : fold soundness at each level (Theorem D when the sponge is modelled as a random
                oracle, with the level's query bound).
    * The event only covers top instances whose first word is the key's `transcriptRepr` (Rust
      checks it, ivc/verifier.rs:62; `Reference.Accepts` does not: hazard H3).
    * `1 ≤ d`: for `d = 0` the statement would be false (`Unroll 0` asks for a valid *inner*
      instance, and the top proof is an outer one).

    Conclusion: the probability that the outer verifier and the accumulator check accept an
    instance for a state `s` that does not unroll `d` levels is at most the sum of the level
    errors.
    Not vacuous: the hypotheses are satisfied with all errors zero by an honest chain (given
    `S.complete`), and the conclusion fails for a verifier that accepts a state with no
    predecessor. Proof: on the complement of the `2d` bad events, do level 0 by hand (`hKS0`,
    `S.sound`, `hFold 0`), then apply `ivc_unroll_core` with depth `d - 1` and
    `Good k inst π := inst = instAt (d - k) ω ∧ π = proofAt (d - k) ω`; `fmt_inj` identifies the
    state of the instance with the decoded one; union bound (`measure_union_le`; an upper bound
    needs no measurability). -/
theorem ivc_depth_bounded
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : Nat) (enc : AccumulatorEncoding)
    (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (S : IvcCircuitSpec app V sponge F numBits enc E.g1 vk C)
    (d : ℕ) (hd : 1 ≤ d)
    (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes) (witAt : ℕ → Ω → C.Witness)
    (εKS εFold : ℕ → ENNReal)
    (hKS0 : μ {ω | verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
                    ¬ C.Satisfied (instAt 0 ω) (witAt 0 ω)} ≤ εKS 0)
    (hKS : ∀ j, 1 ≤ j → j < d →
      μ {ω | V.AcceptsProof (Gₜ := Gₜ) params vk (instAt j ω) (proofAt j ω) ∧
             ¬ C.Satisfied (instAt j ω) (witAt j ω)} ≤ εKS j)
    (hFold : ∀ j, j < d → μ {ω | BadFold params vk (S.decode (witAt j ω))} ≤ εFold j)
    (hchain : ∀ j ω,
      instAt (j + 1) ω = ivcInst app enc E.g1 (S.decode (witAt j ω)).vkRepr
        (S.decode (witAt j ω)).prevState (S.decode (witAt j ω)).prevAcc ∧
      proofAt (j + 1) ω = (S.decode (witAt j ω)).prevProof) :
    μ {ω | verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
           accumulatorOk E params vk (some enc) (instAt 0 ω) ∧
           ∃ (s : app.State) (a : KzgAcc (Fr p) G₁ G₂ Gₜ),
             instAt 0 ω = ivcInst app enc E.g1 vk.transcriptRepr s a ∧
             ¬ Unroll app
                 (fun s' => ∃ a', ValidIn V E params vk enc
                   (ivcInst app enc E.g1 vk.transcriptRepr s' a'))
                 d s}
      ≤ ∑ j ∈ Finset.range d, (εKS j + εFold j) := by
  sorry
```

Notes on these two statements.

* `ivc_unroll_core` starts from an accepted proof of the *inner* verifier; the top level of `ivc_depth_bounded` uses `Reference.verify`
  with `Hout` instead, so its proof does the first step by hand (same argument) and then calls the core with `d - 1`.
* Omitted from both snippets for brevity, and needed: the side conditions of `accumulatorOk_asPublicInput_iff`
  (`AccumulatorVerdict.lean:1415-1424`), namely `enc.kind = .pointAndScalar`, `enc.limbShapeOk = true`, `G1CodecLaws E.g1`,
  `2 ^ 224 ≤ p`, `p < 2 ^ 256`, and `enc.offset = 1 + app.fmtSize`; and `2 ^ truncBits numBits ≤ p` if the fold bound is instantiated.
* `IvcCircuitSpec` is indexed by `vk` because the step relation evaluates named scalars on `selfVkFixedBases vk`; it is a hypothesis about
  the circuit *for a key of that circuit* and is meant to be used together with `KeyOf C vk`.
* The probability space is abstract on purpose: the theorem is a union bound over named events. Whether `Ω`, `instAt`, `witAt` come from
  `VCVio`'s `OracleComp` semantics or from ArkLib's knowledge-soundness game is decided by the main development; the statement does not
  depend on it. This also keeps the theorem out of reach of any unfinished upstream proof (decision 7).
* Extractor growth is visible only through `εKS j` and `εFold j`: when they are instantiated (for example `εFold j = (Q_j + 1) *
  foldBadBound / p` with `Q_j` the query count of the level-`j` adversary), the dependence on `j` is where `g^(j)` of section 4.4 appears.
* A corollary with a height function turns `Unroll` into reachability:

```lean
/-- *(new)* With a step counter that the decider bounds, unrolling is reachability from genesis
    in at most `d` steps. `height (step s tw) = height s + 1`, genesis iff height 0. -/
theorem unroll_reaches_genesis (app : IvcApp p) (StillValid : app.State → Prop)
    (height : app.State → ℕ)
    (hstep : ∀ s tw, height (app.step s tw) = height s + 1)
    (hgen : ∀ s, app.isGenesis s ↔ height s = 0)
    (d : ℕ) (s : app.State) (hs : height s ≤ d) (hpos : 0 < height s)
    (h : Unroll app StillValid d s) :
    ∃ (k : ℕ) (chain : Fin (k + 1) → app.State), k ≤ d ∧ chain 0 = s ∧
      app.isGenesis (chain (Fin.last k)) ∧
      ∀ i : Fin k, ∃ tw, chain i.castSucc = app.step (chain i.succ) tw := by
  sorry
```

  Proof sketch: induction on `d`. `d = 0` contradicts `hpos` with `hs`. For `d + 1`: the `genesis` case is a chain of one step; in the
  `step` case the predecessor has height `height s - 1 <= d`: if that is 0 it is a genesis state by `hgen` (one-step chain), otherwise the
  induction hypothesis applies; `stop` cannot occur at `d + 1`. The `stop` alternative is thus never used: with a bounded counter the
  conclusion does not depend on `StillValid`.

### 5.7 Verifier-side completeness of this layer (decision 3)

* `KzgAcc.check_trivial` and `accumulate_check_of_all` (5.1, 5.2): accepted accumulators exist and are closed under folding.
* With `accumulatorOk_asPublicInput_iff` (existing, `AccumulatorVerdict.lean:1415-1424`): the public inputs
  `pre ++ asPublicInput (trivial names)` satisfy `accumulatorOk` (needs `CollapsedShape names (trivial names)`: true by inspection of
  `KzgAcc.trivial`, `Accumulator.lean:769-773`, when the keys of the zero map are exactly `names` in order; to be proved).
* `IvcCircuitSpec.complete`: an honest chain of any length has satisfying witnesses at every level.

---

## 6. Hazards, with evidence

**H1. The sponge that derives `r` is not ported.** `KzgAcc.accumulate` takes `r` as an argument
(`Reference/Exec/Accumulator.lean:810-829`; module docstring `:29-36`, `:112-114`; "not ported" list `:868-931`;
`formal/docs/port-audit.md:601` marks `KzgAcc.accumulate` as assumed in `r`, `:635` lists the Poseidon sponge as not ported). Rust:
`r = <S::SpongeChip as HashCPU>::hash(hash_input)` (`circuits/src/verifier/accumulator.rs:224-227`). Consequence: every statement about a
fold has the sponge as a parameter; Theorem D models it as a random oracle; nothing can be said about Poseidon itself.

**H2. The inner verifier is not `Reference.verify`.** The in-circuit verifier and `IvcVerifier::verify` use a Poseidon transcript over field
elements (`circuits/src/verifier/transcript_gadget.rs:14-162`, `types.rs:129-137`). The port's transcript hash is
`Hash := Bytes → H256` (`Reference/Exec/Native.lean:110`) driving a byte-absorbing transcript (`Transcript.initWithHash H π`,
`Reference/Verdict.lean:91-92`). I did not find a Poseidon-transcript instantiation in the port, and I did not verify that the transcript
code is generic enough to host one. Also the circuit does not check the end of the proof, and parses malformed encodings to default
values (section 2.1), where `Reference.verify` calls `t.assertEmpty` and fails on malformed points. So Theorem E's inner levels are about a
**second verifier** (`InnerVerifier` in 5.5). Options: (a) keep it an abstract parameter with its knowledge soundness assumed (the
recursion theorem needs that assumption anyway, 4.4); (b) generalise the port's transcript and port the Poseidon transcript, to relate the
inner verifier to `Verifier.prepare` (which is transcript-generic at the level of `TranscriptM`). I recommend (a) for this plan, with (b)
recorded as future work.

**H3. `Reference.Accepts` checks neither `vk_repr` nor the decider.** Rust: `instance.vk_repr == vk.transcript_repr()`
(`aggregation/src/ivc/verifier.rs:62`) and `state.decider()` (`:66`). Lean: `Accepts` (`Reference/Accepts.lean:88-95`) and `accumulatorOk`
(`AccumulatorVerdict.lean:338-346`) do neither; `formal/docs/accumulator-study.md` Q8 notes the same for the contract. And
`VerifyingKey.transcriptRepr` is a stored field, not computed from the key (`Reference/Exec/VerifyingKey.lean:61-77`). Can a prover choose
the vk? In the circuit the commitments are only names, and `vk_repr` is a public input (`ivc/circuit.rs:38-43`, `:144-150`), so a prover
is free to put any `vk_repr` in the instance; what it then proves is "the inner proofs verify with transcripts seeded by that value, and
their deferred MSMs, *evaluated on the outer key's commitments*, satisfy the pairing". The evaluation is always on the outer key
(`accumulatorOk` uses `selfVkFixedBases vk`), so the prover cannot substitute other commitments; it can only change the transcript seed.
Two ways to handle it: (i) add the premise `inst[0] = vk.transcriptRepr` (and the decider) to the IVC theorem, as the event of
`ivc_depth_bounded` does (5.6): this is what Rust checks, and it is the safe choice; (ii) prove it unnecessary, which requires `KeyOf` and the inner knowledge-soundness
assumption to be uniform in `transcriptRepr`. I recommend (i), and recording that an on-chain deployment must check `vk_repr` somewhere.

**H4. Truncated powers.** `T128(r^i)`, each power truncated separately (`Arith.lean:342-344`; Rust `accumulator.rs:228-230`). Rigorous
bound only for two inputs (4.1). Every truncated fold in the repository has two inputs (section 1.4); the wider fold of `light_aggregator`
is compiled only without the feature (`aggregation/src/lib.rs:12-15`). The Lean `KzgAcc.accumulate` allows any arity with truncation (rule
R8 keeps both `cfg` branches, `:819-822`): the soundness theorem must carry `accs.size = 2 ∨ F.truncatedChallenges = false`.

**H5. The hash input of `r` omits the fixed bases, the key, a domain tag, the arity and all lengths.** It is the bare concatenation of
`as_public_input` of the inputs (`accumulator.rs:224-225`; `msm.rs:210-221` writes bases, scalars, fixed scalars with no length prefix).
Harmless under two conditions that the theorem must state: the fixed bases are determined before `r` (true when the key is fixed, see H3),
and the encoding is injective at the shape in use (the circuits fix the shapes). Without a fixed shape two different tuples can have the
same encoding.

**H6. `from_dual_msm` overwrites, the circuit adds.** Off-circuit: `fixed_base_scalars.insert(name, scalar)` (`accumulator.rs:106`, `:111`,
`:115`; Lean `accMapInsert`, `Accumulator.lean:439-447`). In-circuit: `add_msm` adds scalars on equal names (`msm.rs:384-405`). If one side of
a `DualMSM` ever carried the same fixed, permutation or `-G` label twice, the off-circuit accumulator would silently lose a term. From
reading `multi_prepare` (`proofs/src/poly/kzg/mod.rs:321+`) I believe each commitment appears once per side, **but I did not verify it**; the
existing end-to-end tests would fail on a mismatch (the circuit constrains the accumulator computed off-circuit), which is evidence, not
proof. The theorem `KzgAcc.eval_fromDualMsm` (5.1) therefore needs the distinct-labels hypothesis, to be discharged for the output of
`Verifier.prepare` or kept as a named side condition. Hypothesis (b) is phrased so as not to depend on it (4.2).

**H7. `MSMKZG::collapse` drops labels under `truncated-challenges`.** `proofs/src/poly/kzg/msm.rs:84-107` (only a `debug_assert` that the
collapsed labels are `NoLabel`/`Advice`); used at `proofs/src/poly/kzg/mod.rs:497-498`. This changes the *shape* of the accumulator produced
by `from_dual_msm`, not its value. Relevant to encoding injectivity (H5) and to completeness, not to soundness.

**H8. Genesis.** `prev_acc` is an unconstrained witness even when `is_genesis(prev_state)` holds (`ivc/circuit.rs:162-173`, `:196-205`); the
proof part is scaled by 0 but `prev_acc` is still folded with weight `T128(r)`. A false `prev_acc` at genesis is caught only by the final
check, with error about `2^-128`. `is_genesis` is user code; a transition system in which a non-genesis state satisfies it makes the
conclusion empty. Dummy proofs parse to default values in the circuit. In the theorem: genesis is a leaf (nothing is extracted below it),
and `IvcApp.isGenesis` is a parameter the user of the theorem must interpret.

**H9. Identity points and encodings.** Encoding A: when the identity flag is 1 the coordinate words are ignored by the reader, and in the
circuit `x`, `y` are unconstrained when `is_id` is set (`circuits/src/ecc/foreign/ecc_chip.rs:166-169`) but still enter the sponge input
(`:226-239`): several encodings of one point, hence several `r` for the same accumulators. Harmless for Theorem D (the map from hash input
to accumulators is still a function). Encoding B rejects the identity (`readAccB`, `AccumulatorVerdict.lean:196-205`;
`pointPairPublicInput` `:293-296`) while `Accumulator::check` accepts `(O, O)`; the trivial accumulator is therefore not expressible in B.
Relevant to completeness statements under B.

**H10. Points Rust never validates.** The Rust accumulator code never checks that an accumulator point read from public inputs is on the
curve or in the subgroup (`formal/docs/accumulator-study.md` Q6); the contract does, through the G1MSM precompile
(`Accumulator.lean:37-39`); the Lean reader goes through the codec (`readAccA`/`readAccB` return `none` on a non-point). In Lean, `G₁` is an
abstract prime-order group, so `accumulatorOk` already means "decodes to a group element". Statements about the Rust `IvcVerifier` taken
literally would need the instance to deserialise to valid points; state the theorems on the Lean reader and record the difference.

**H11. Accumulators mixing verifying keys.** Fixed-base names are prefixed by a vk name; `-G` is shared (`circuits/src/verifier/mod.rs:89-97`,
`:119`). Two accumulators over different keys can be folded only if their prefixes differ and the checker supplies both sets of bases;
`single_circuit_aggregation.rs` keeps them apart instead (`"self_vk"` for the IVC accumulator, `"inner_vk"` for the state's, `:294-300`,
checked separately at `:167`). Using one prefix for two keys would add scalars of different bases under one name: unsound, and nothing in
the types prevents it. `accumulatorOk` knows only `"self_vk"` and the outer key (`selfVkFixedBases`, `AccumulatorVerdict.lean:232-238`): it
is correct for pattern P1, and for P2 only with an empty tail or encoding B. A specification for a wrap circuit whose public accumulator
still carries inner-key names is **not expressible** with the current `accumulatorOk`.

**H12. Shape of encoding A is not checked by the Rust encoder.** `CollapsedShape` (`AccumulatorVerdict.lean:262-275`) is a hypothesis of the
round-trip theorem `accumulatorOk_asPublicInput_iff` (`:1415-1424`); nothing in Rust enforces it (the producers collapse first,
`aggregation/src/ivc/prover.rs:112-113`). In `StepRel` (5.5) it appears as `acc_shape` and `prev_shape`, which the circuit does enforce
(`assign_collapsed_accumulator`, `verifier_gadget.rs:181-206`).

**H13. Native check against the contract's batched pairing.** Three different verdicts (section 3): V1 folds with a truncated Poseidon
scalar (weight on the instance accumulator), V2 checks twice, V3 batches with an untruncated Keccak scalar with `0` mapped to `1`. They
agree except on cancellation events of different probabilities (about `2^-128` per query for V1 under truncation, about `2/p` per query
for V3). The theorems should be about V2; V1 and V3 are corollaries with their own error terms. A proof accepted by V3 need not be accepted
by V1 and conversely (on the cancellation events).

**H14. The recursion theorem is conditional in a way the single-proof theorem is not** (4.4, 4.3.7). Two assumptions, not one: the hash
inside the circuit (a random-oracle-relative circuit hypothesis would be unsatisfiable, making the theorem vacuous), and knowledge
soundness against extractor-derived adversaries, which the AGM does not cover. I found no published PCD-in-AGM theorem to cite.

**H15. No depth is enforced.** The circuit has no counter (2.3). "Depth-bounded" must be read as "unrolled `d` levels" (`Unroll`), or the
application must carry a counter that the decider bounds; `Reference.Accepts` does not run a decider (H3).

**H16. Lemmas need well-sizedness.** `AccMsm.eval` zips (`Accumulator.lean:519-523`; `msmSpecific`, `Exec/Kzg/Msm.lean:86-90`): an `AccMsm`
with unequal sizes evaluates to something that is not linear under `accumulateWithR`. Every algebraic lemma carries `WellSized`; `readAccA`
and `readAccB` produce well-sized accumulators (one base, one scalar per side), to be proved once.

---

## 7. Summary of recommendations

1. State the accumulator's soundness as **pure algebra plus a counting bound** (5.1, 5.2): no AGM, no hardness assumption; two inputs when
   truncated, any arity otherwise. First prove the six missing evaluation lemmas: nothing exists yet about `accumulate`, `collapse`,
   `fromDualMsm`, `trivial`.
2. Keep the top-level verdict `Reference.Accepts` (two checks); treat `verify_final` and the contract as corollaries.
3. State hypothesis (b) as `IvcCircuitSpec` (5.5): semantic about the proof part, syntactic about the fold; both directions.
4. Prove the recursion theorem as a **deterministic core** (`ivc_unroll_core`) plus a union bound (`ivc_depth_bounded`), with level-wise
   knowledge soundness of an abstract inner verifier and level-wise fold soundness as explicit hypotheses with explicit errors. Say in the
   specification that the inner-level hypotheses are heuristic for two distinct reasons (hash in circuit; extractor-derived adversaries).
5. Add `inst[0] = vk.transcriptRepr` (and the decider) as premises of the IVC statement.

