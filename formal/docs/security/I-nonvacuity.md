# I. Non-vacuity (T8): crude skeleton

Status: crude skeleton (2026-12-24), written under a 20-minute limit. Files:
`formal/security/MidfallSecurity/Witness/`. Build: `cd formal/security && lake build
MidfallSecurity.Witness.GateAccept MidfallSecurity.Witness.Stated`. Scratch checks:
`formal/security-prototypes/I-nonvacuity/`. Source: prototype P2
([research/P2-toy-accepted-run.md](research/P2-toy-accepted-run.md)), whose files are kept.

## 1. What is in the package

| File | Content | State |
|---|---|---|
| `ToyGroup.lean` | `ToyG p = Multiplicative (ZMod p)`, its `PrimeOrderWith`, `Module`, `AdmissiblePairing` (all fields proved), codec, hash, environment, coefficient-list polynomials, `Setup` | compiles, no `sorry` |
| `Gate.lean` | field `ZMod 7681`, domain `n = 16` (a literal `#guard`ed equal to `EvaluationDomain.new fc 3 4`), the gate `q·(a² − inst)`, the gate-only fixture `proveGates` | compiles, no `sorry` |
| `GateLit.lean` | the key and the honest proof as numerals, `#guard`ed equal to the fixture's output; `ok_of_isOk`, `openingError_of` | compiles, no `sorry` |
| `GateAccept.lean` | the kernel-checked theorems below | **[proved]** |
| `Full.lean` | the general fixture `proveFull`; the circuit with a gate, a copy constraint on two permutation columns, one LogUp lookup, one trash argument (`csWith perm lookup trash`); `verdictOf`; the false statement `instFalse = [4, 9, 17]` and its forged proof `msgsForged` | compiles, no `sorry` |
| `Stated.lean` | the remaining witnesses, stated | **[compiled]**, proofs `sorry` |

## 2. Proved by the kernel

```lean
theorem gate_accepts :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsLit = .ok ()
theorem gate_rejects_bad_eval :
    verifyMsgs (Gₜ := G) env toyHash Features.solidity params vkLit inst msgsBadEval =
      .error (.error .opening)
theorem gate_verify_accepts :
    Reference.verify (Gₜ := G) env toyHash Features.solidity params vkLit inst gateProofBytes
      = .ok ()
```

Each is `decide +kernel` on a Boolean test, then a two-line lemma. Never `native_decide`.
Axioms (P2, `#print axioms`): `propext`, `Classical.choice`, `Quot.sound`.

## 3. Kernel costs

| Check | Cost |
|---|---|
| `GateAccept.lean`, all three theorems (`lake build`, this session) | 21 s for the module |
| One theorem alone (P2, machine under load) | 9 to 13 s, 3.5 to 3.8 GB max RSS |
| Prover and verifier together in the kernel, gate only (P2, K7) | 21 s, 6.2 GB |
| Prover and verifier in the kernel, gate and copy constraint (this session, `kfull.lean`) | did not finish in 400 s (over 4 min of CPU); killed. So the remaining configurations need literals, as `GateLit` |
| `decide`, `rfl`, `with_unfolding_all rfl` | fail (P2 §4) |

## 4. Stated, checked by compiled evaluation only

All are in `Stated.lean` with `sorry` proofs. Each was run by `#eval`
(`security-prototypes/I-nonvacuity/check.lean`, `check2.lean`): evidence, not a theorem.

| Statement | `#eval` result |
|---|---|
| `perm_accepts`, `lookup_accepts`, `trash_accepts`, `full_accepts` | `ok` for each |
| the four `*_rejects_bad_witness` (`a₂ = 6`, gate false on row 2) | `error` for each |
| `forgery_accepts`: the false statement `instFalse` accepted with the trapdoor openings | `ok` |
| `not_square_17` | true (no `a` with `a·a = 17` among the 7681 elements) |
| `srs_falsifier`: `params` on `σ = 5 ≠ tau`, false statement accepted | not run; follows from the pairing equation at `σ` |

The forgery shows that the root disjunct of T3 is needed and that a known setup secret supports
no claim (SPEC V7).

## 5. What the witness covers (V2) and what it does not

Covered on the toy instance: one and two permutation columns (two product polynomials, so the
link identity runs), one lookup with one chunk, one trash argument, one gate, one point set for
the gate-only key and several for the full key, committed instances on, truncated challenges on
(`numBits = 13` gives a one-byte cut, so the truncation really cuts).

Not covered: two gates, two lookups, two chunks, two phases, user challenges, simple selectors,
the accumulator. Only tested on BLS12-381 (by the corpus, never by the kernel): everything at the
real group and the real Keccak.

What the spec may claim today: the Reference verifier returns `ok` on one input, checked by the
kernel (gate-only key), and rejects a one-value mutation of it. It may not yet claim V1 (the joint
witness is stated, not proved) nor that `KeyOf`, `EnvOk`, `SrsOf` hold on it (Core does not exist).

## 6. Owed

1. Literals for the four configurations and the forgery (as `GateLit`), then the `sorry`s of
   `Stated.lean` by `decide +kernel`.
2. With Core: `KeyOf`, `EnvOk`, `SrsOf` on the toy instance; `Satisfied` for its assignment.
3. Falsifiers (SPEC §8 V3), planned constructions:
   - `SelectorsLinear`: gate `[s·A, A]` with `s` simple; the verifier attaches `s` to both, so
     `A` is free where `s = 0`; false statement on such a row. The fixture must multiply a
     selector-tagged term by `s(z)` and read the selector as 1 (it assumes no simple selector).
   - Boolean lookup selector: selector values `1, −1` on two rows with the same non-member
     input; the LogUp sum cancels.
   - Characteristic bound: a non-member input `p` times; needs a small prime (`p = 97`, `n = 16`,
     eleven inputs per row: ten of `a`, one of `b`).
   - `inst.size ≤ n`: seventeen public inputs at `n = 16`, the verifier sees `inst₀ + inst₁₆` on
     row 0 (SPEC §10.7, read, not run).
   - Coset disjointness: `δ = 1` and the copy `(a, 0) = (b, 0)`; then `σ` equals the identity
     labels and the copy is not checked.

## Work breakdown

| Item | Lines | Difficulty | Depends on | Risk |
|---|---|---|---|---|
| Literals and kernel proofs for the four configurations and the forgery | 200 | easy | none | kernel memory |
| `not_square_17` by `decide +kernel` | 5 | easy | none | time |
| `srs_falsifier` | 60 | easy | fixture | none |
| `KeyOf`, `EnvOk`, `SrsOf`, `Satisfied` on the toy | 200 | medium | Core | Core's definitions |
| Five falsifiers | 600 | medium | Core, fixture with simple selectors, a second prime | the challenges may hit a failure point: change `transcriptRepr` to draw again |
