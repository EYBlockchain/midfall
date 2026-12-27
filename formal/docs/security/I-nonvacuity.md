# I. Non-vacuity (T8)

Status: crude skeleton (2026-12-24), then proof wave W2.I1 to W2.I5 and W3.3 (2026-12-27).
Files: `formal/security/MidfallSecurity/Witness/`. Build: `cd formal/security && lake build
MidfallSecurity.Witness.Stated` (imports every module below; build the kernel-check modules
one at a time, they need 6 to 15 GB each, see §3). Scratch checks:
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
| `FullLit.lean` | the messages of every run of `Full.lean` as numerals (`permLit`, `permBadLit`, … `forgedLit`, `srsForgedLit`), each `#guard`ed equal to the fixture's output; the nine link lemmas `msgsOf_* : msgsOf … = …Lit`, `msgsForged_eq` | compiles; **the nine links are `sorry`** (§3: the kernel cannot run `proveFull`) |
| `PermAccept`, `LookupAccept`, `TrashAccept`, `FullAccept` | `*_accepts_lit`: the verifier accepts the literal honest proof; `*_rejects_lit`: it rejects the literal bad-witness output | **[proved]**, two kernel checks per module |
| `ForgeAccept.lean` | `forged_accepts_lit`: the trapdoor forgery of `instFalse` is accepted | **[proved]** |
| `SrsForge.lean` | `srs_forged_accepts`: with parameters on `σ = 5`, a forgery of `instFalse` is accepted; control (rejected under `params`) by `#guard` | **[proved]** |
| `CoreToy.lean` | `gateCircuit`, `gateAssignment`; `toyCodec_laws`, `gate_envOk`, `gate_srsOf`, `gate_deltaOf`, `gate_keyOf`, `gate_keyOf_lit`, `gate_satisfied`, `gate_jointWitness` | **[proved]**, no `sorry` |
| `Stated.lean` | the statements of the crude skeleton, now proved from the kernel checks and the links | `not_square_17`, `srs_falsifier` **[proved]**; the other nine **[proved modulo the links]** |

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

Added in the 2026-12-27 wave, each with the same three axioms only:

```lean
theorem not_square_17 : ∀ a : F, a * a ≠ 17                       -- Stated
theorem perm_accepts_lit : verifyMsgs … (setupOf true false false).vk inst permLit = .ok ()
theorem perm_rejects_lit : verifyMsgs … (setupOf true false false).vk inst permBadLit ≠ .ok ()
-- the same pair for lookup (false true false), trash (false false true), full (true true true)
theorem forged_accepts_lit :
    verifyMsgs … params (setupOf true true true).vk instFalse forgedLit = .ok ()
theorem srs_forged_accepts : verifyMsgs … (ParamsVerifierKZG.ofParams (.ofAdd 1) (.ofAdd 5))
    (setupOf true true true).vk instFalse srsForgedLit = .ok ()
theorem srs_falsifier : ∃ ms, verifyMsgs … (ofParams (.ofAdd 1) (.ofAdd 5)) … instFalse ms = .ok ()
theorem gate_jointWitness : Statements.JointWitness (p := 7681) (G₁ := G) (G₂ := G) (Gₜ := G)
```

`perm_accepts`, `lookup_accepts`, `trash_accepts`, `full_accepts`, the four
`*_rejects_bad_witness` and `forgery_accepts` (`Stated.lean`) follow from the kernel checks on
the literals and the links of `FullLit.lean`, which are `sorry`: their `#print axioms` includes
`sorryAx`. The literals are the fixture's output by `#guard` (compiled evaluation) only.

## 3. Kernel costs

| Check | Cost |
|---|---|
| `GateAccept.lean`, all three theorems (`lake build`, this session) | 21 s for the module |
| One theorem alone (P2, machine under load) | 9 to 13 s, 3.5 to 3.8 GB max RSS |
| Prover and verifier together in the kernel, gate only (P2, K7) | 21 s, 6.2 GB |
| Prover and verifier in the kernel, gate and copy constraint (this session, `kfull.lean`) | did not finish in 400 s (over 4 min of CPU); killed. So the remaining configurations need literals, as `GateLit` |
| `decide`, `rfl`, `with_unfolding_all rfl` | fail (P2 §4) |

Wave of 2026-12-27 (`/usr/bin/time -l`, max RSS includes about 2 GB of imports; the machine was
shared with other agents, load average between 10 and 450, so wall times are upper bounds and
the CPU time is the better measure):

| Check | Module time | CPU (user + sys) | Max RSS |
|---|---|---|---|
| `not_square_17` (7681 cases, needs `maxRecDepth 100000`) | about 5 s in a scratch file | — | 2.4 GB |
| `PermAccept` (accept and reject, 23 messages) | 81 s | 65 + 11 s | 9.7 GB |
| `perm_accepts_lit` alone (scratch) | 86 s wall | 37 + 30 s | 7.4 GB |
| `LookupAccept` (two checks, 20 messages) | 67 s | 56 + 10 s | 8.4 GB |
| `TrashAccept` (two checks, 14 messages) | 37 s | 33 + 7 s | 6.0 GB |
| `FullAccept` (two checks, 32 messages, joint key) | 734 s wall | 129 + 261 s | **14.5 GB** |
| `ForgeAccept` (one check, joint key) | 1257 s wall (load above 100) | 85 + 276 s | **12.4 GB** |
| `SrsForge` (one check, joint key) | 268 s | 62 + 56 s | **14.5 GB** |
| `CoreToy` (all of W3.3; small `decide +kernel`s) | 42 s | 5 + 9 s | 2.0 GB |
| `FullLit` (ten `#guard`s, compiled evaluation of `proveFull`) | 13 s | — | — |
| the same perm check with the key written as a literal (`vkLit`-style) | killed at 400 s wall | over 145 s | — |
| the links `msgsOf_* = *Lit` by the kernel | not attempted: `kfull.lean` above (prover and verifier, perm) was killed at 400 s | | |

So the brief's 4 GB per check holds only for the gate-only key: the copy-constraint, lookup
and trash keys need 6 to 10 GB, the joint key 12 to 15 GB, most of it page faults (the high
system time). Run these modules one at a time, never beside another heavy build. Writing the
key as a numeral literal made the check slower, not faster (one run, under load; the cause was
not investigated), so the theorems keep `(setupOf …).vk`, the statement's own form.

## 4. What is still evidence only

| Statement | Status |
|---|---|
| the nine links `msgsOf_* = *Lit`, `msgsForged_eq` (`FullLit.lean`) | `sorry`; `#guard` (compiled evaluation) passes for each |
| control of `srs_forged_accepts` (same messages rejected under `params`) | `#guard` in `SrsForge.lean` |
| `KeyOf`, `Satisfied` for the circuits with a permutation, a lookup or a trash argument | not stated (W3.3 was done for the gate-only circuit first, §6) |

The forgery shows that the root disjunct of T3 is needed and that a known setup secret supports
no claim (SPEC V7). `srs_falsifier` shows that `SrsOf` cannot be dropped: with the parameters
built on a scalar the prover knows, a false statement is accepted.

## 5. What the witness covers (V2) and what it does not

Covered on the toy instance: one and two permutation columns (two product polynomials, so the
link identity runs), one lookup with one chunk, one trash argument, one gate, one point set for
the gate-only key and several for the full key, committed instances on, truncated challenges on
(`numBits = 13` gives a one-byte cut, so the truncation really cuts).

Not covered: two gates, two lookups, two chunks, two phases, user challenges, simple selectors,
the accumulator. Only tested on BLS12-381 (by the corpus, never by the kernel): everything at the
real group and the real Keccak.

What the spec may claim today (2026-12-27):
* V1 on the gate-only key, fully kernel-checked: `gate_jointWitness` proves
  `Statements.JointWitness`: `EnvOk`, `DeltaOf`, `SrsOf`, `KeyOf` (every field, none vacuous
  except those about arguments the circuit lacks), `inst.size ≤ n`, and the byte-level verifier
  accepts. `gate_satisfied` adds `Circuit.Satisfied` for the same instance.
* The verifier accepts the honest proofs of the copy-constraint, lookup, trash and joint keys
  and rejects the bad-witness outputs, kernel-checked on the literal messages; that the literals
  are the fixture's output is compiled evaluation only.
* Two falsifiers (V3, V7): the known-secret forgery and the `SrsOf` falsifier.

**Finding about the spec (V2).** `Statements.JointWitness` is an existential over the circuit,
so the gate-only circuit proves it: it does not ask for a permutation, a lookup or a trash
argument. A joint witness that covers the arguments needs either a stronger statement (for
example the circuit's arguments as parameters, or a conjunction over the four configurations)
or `KeyOf` proved for `csWith true true true`. Not changed here: statements are frozen.

## 6. Owed

1. The nine links of `FullLit.lean` by the kernel. Not affordable as the fixture is written:
   `proveFull` interpolates two polynomials on 64 points (4096 powers each, `npow` unfolded
   linearly by the kernel) and runs the verifier's query assembly 64 times. A cheaper route: a
   second fixture whose quotient and `f` are computed by division (as `proveGates`), proved
   equal to the literal by the kernel; `verdictOf` would then have to be restated on it (a
   statement change, owner's decision).
2. W3.3 for the circuits of `Full.lean`: a Core `Circuit` for `csWith perm lookup trash` (`σ` the
   swap of `(0, 1)` and `(1, 0)`, identity elsewhere), then `KeyOf`. The new obligations are
   `PermutationOk` (bijection on the usable cells, `δ^(16) ≠ 1`), `sigma` (the same
   interpolation lemma, `interpolate_eq_toPoly`), `LookupSelectorsBoolean` (constant 1),
   `char` (`usable · 1 < 7681`). Expected to hold; not yet checked.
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

| Item | Lines | Difficulty | Depends on | Risk | State |
|---|---|---|---|---|---|
| Literals and kernel proofs for the four configurations and the forgery | 200 | easy | none | kernel memory | **done** 2026-12-27 (verdicts on literals proved; the nine links `sorry`) |
| `not_square_17` by `decide +kernel` | 5 | easy | none | time | **done** |
| `srs_falsifier` | 60 | easy | fixture | none | **done** |
| `KeyOf`, `EnvOk`, `SrsOf`, `Satisfied` on the toy | 200 | medium | Core | Core's definitions | **done for the gate-only circuit**, with `gate_jointWitness`; the full circuit owed (§6.2) |
| The links by the kernel (a division-based fixture) | 300 | medium | statement change for `verdictOf` | kernel time |  |
| Five falsifiers | 600 | medium | Core, fixture with simple selectors, a second prime | the challenges may hit a failure point: change `transcriptRepr` to draw again |  |
