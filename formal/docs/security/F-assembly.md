# F. Assembly: the record `Layers.ofLayers` and the chains of T1 to T8

Status (2026-12-27, wave 2, task O3.1): **[compiled]**, no `sorry` in the layer's files
(`cd formal/security && lake build MidfallSecurity.Assembly.Layers MidfallSecurity.Assembly.Ivc`).
Base: commit 51397ee1. Nothing imports the two files yet (the root `MidfallSecurity.lean` is to
add them).

| File | Content |
|---|---|
| `Assembly/Layers.lean` | the four fields of layer A (`slotOf`, `scheduleOf`, `absAccepts`, and `Abs.challenges`); `Pending`, the twelve fields with no definition yet; `Layers.ofLayers`; T1 for the record unfolded (`refinement_ofLayers_iff`); the links between headlines (§3); the named missing links `WideInputsRejected`, `AbsRefinesVerify`, `HonestAccepted` |
| `Assembly/Ivc.lean` | T6 for layer H's recursion (`ivcDepthBounded_of_ivc`), with `levelSound`, `foldBound` |
| `Assembly/T5.lean` | T5 (`t5`), not of this task |

What the chapter says, in order: §1 the record, field by field, with the checks V4, V13, V14;
§2 the intended statement of every field that waits; §3 the chain of every headline; §4 what is
false or vacuous once the record is filled; §5 the statement changes it asks for; §6 the work
breakdown.

## 1. The record, field by field (F1)

`Layers.ofLayers (pend : Pending p G₁ G₂ Gₜ) : Layers p G₁ G₂ Gₜ` is a family: the four fields
that have a compiled definition of the right shape are filled with it, the twelve others are the
fields of `pend`. A field is not filled with an invented value: an empty `Honest` or `Prover`, or
`ksExperiment := 0`, would make T2 or T4 vacuous; `BadChallenge := True` would make T3 vacuous.
T1 reads none of the pending fields, so T1 for the record is a statement about the real
definitions already (`refinement_ofLayers_iff`).

| Field | Filled by | File : declaration | V4 | V13 | V14 |
|---|---|---|---|---|---|
| `challenges` | the closed form of the hash chain | `Abstract/Chain.lean` : `Abs.challenges` | met: encoders and the hash only, no Reference call on proof data | — | the chain is defined for every message list; T1's slot condition says when it is the run's (`challenge_eq`, open) |
| `slot` | `Msg.slot` read as a Boolean (`.g1 ↦ true`) | `Assembly/Layers.lean` : `slotOf`, `isPoint` | met | — | — |
| `schedule` | `Reference.schedule vk F` read as Booleans; does not read `inst` | `Assembly/Layers.lean` : `scheduleOf`; `map_slotOf_eq_iff` | met (the schedule is a function of the key) | — | — |
| `AbsAccepts` | `inst.size < 2^31 ∧ ∃ V, Abs.Accepts E F vk τ ch inst (Abs.parse vk F ms) V` | `Assembly/Layers.lean` : `absAccepts` | **not met at 51397ee1** (`lagrange` calls `lagrangeTriple`, `identities` calls `partiallyEvaluateIdentities`); **met after A's wave-2 patch** (own formulas `Formulas.lagrangeOf`, `Formulas.identitiesOf`, decision S18(b)) | — | met: `Abs.parse` reads by position and T1 states the slot pattern separately |
| `BadChallenge` | pending | §2.2 | — | — | — |
| `errPoly` | pending | §2.3 | — | its type has no `τ` (C2) | — |
| `Honest`, `honestMsgs`, `IdentitiesHold`, `NoFailurePoint` | pending (layer F's own) | §2.4 | — | — | — |
| `Prover`, `ksExperiment`, `rootAdvantage`, `rounds`, `roundError`, `chainError` | pending (layer G) | §2.5 | — | — | — |

Why the size conjunct in `absAccepts`: the verifier's window of public inputs is computed in
`i32` (`plonk/verifier.rs:370`, D9). Layer A's `verify_refines_abs` assumes `inst.size < 2^31`,
and T1 has no such hypothesis. SPEC §7.1 makes the verifier's own failure points on its input
conjuncts of the abstract verifier, so the bound goes there, and T1's left-to-right direction
then needs the link A0 (§3.1) for inputs of `2^31` entries or more.

Robustness to A's wave-2 patch: that patch removes `Abstract.KeyShape` and `KeyShape.ofCore`
(decision S18(a)). `refinement_mp_ofLayers` passes the key hypothesis through
`first | exact Abstract.KeyShape.ofCore hK.shape | exact hK.shape`, which builds before and
after the merge (checked: `first` falls through on an unknown identifier).

## 2. The fields that wait: intended statements

### 2.1 Why they cannot be filled today

| Field | Missing piece | Owner |
|---|---|---|
| `BadChallenge` | the run's polynomial environment (B's `extractEnv`, in patch B-wave2); the Core → C adapter (`Cell`, the `Equiv.Perm` of `σ`); D's row reading of `lookupPolys`; E's `Grouped.ofRun`; the cut `E.field.numBits`, not in the field's type (§4.4) | F, C, D, E; statement change F-2 |
| `errPoly` | E's `Grouped.ofRun` (with C10) and `numBits` (§4.4) | E; F-2 |
| `Honest` … `NoFailurePoint` | layer F's honest run (§2.4) | F |
| the six game fields | the Reference instance of `Game.ChainProtocol` and its `Laws` (§3.4); `rootAdvantage` has no environment (§4.3) | G, F; F-1 or the adapter of §4.3 |

### 2.2 `BadChallenge`

An inductive with one constructor per row of SPEC §6.3. Each constructor names its layer's bad
set on data fixed before the challenge. Below, `env := extractEnv C τ N ms ρ` (B), `Γ :=
Grouped.ofRun …` (E), `nb := numBits` (§4.4). Each set must be the one whose count the layer
proves.

| Constructor | Holds when | Layer's set and count |
|---|---|---|
| `theta` | `ch.θ ∈ badTheta u R` for the rows `R` of some lookup read from `env` | D `Logup/Sound.lean` : `badTheta`, `atMost_badTheta` |
| `betaLookup` | `ch.β ∈ badBeta …` for a lookup | D : `badBeta`, `atMost_badBeta` |
| `betaPerm`, `gamma` | `ch.β ∈ badBeta E v ι τ`, `ch.γ ∈ badGamma … ch.β` on the cells of `env` | C `Permutation/Count.lean` : `atMost_badBeta`, `atMost_badGamma` |
| `trash` | `ch.trash ∈ badTrashAll …` | B `Vanishing/Trash.lean` : `atMost_badTrashAll` |
| `y` | `ch.y ∈ badY …` | B `Vanishing/Quotient.lean` : `atMost_badY` |
| `x` | `ch.x ∈ badX …` (the domain, or a root of the residual) | B : `atMost_badX` |
| `x1` … `x4` | `ch.x1 ∈ bad1 Γ …`, …, `ch.x4 ∈ bad4 Γ …` | E `Opening/Rounds.lean` : `atMost_bad1` … `atMost_bad4` |

Condition for V13: no constructor may name `τ`. The type gives each constructor `τ` (through
`Reps τ N ms`), so the inductive must read `ρ` only through `ρ.poly`.

### 2.3 `errPoly`

`errPoly C F vk inst N ms polys ch := -(Γ.residual …)` with `Γ := Grouped.ofRun vk F inst ms
polys ch numBits`, the opening identity's polynomial (E §5). V13 is met by the type (no `τ`, C2).
The third disjunct of `Outcome` is then E's root case of `opening_sound` (proposal C3).

### 2.4 The honest prover (layer F's own definitions)

* `HonestRun C N`: the polynomials of every committed message (advice, multiplicities,
  permutation products, helpers and accumulators, trash, quotient limbs, `f`, `π`'s quotient),
  each of degree `< N`, and the scalar messages.
* `honestMsgs h τ`: the commitments under `τ` and the scalars, in the schedule's order.
* `IdentitiesHold h ch inst`: the scalars are the polynomials' values at the points that `ch`
  gives; the advice interpolates a satisfying assignment at `ch.user`; the permutation, lookup,
  trash and quotient polynomials are the ones built from it at `ch.β, ch.γ, ch.θ, ch.trash,
  ch.y`; `inst.size ≤ C.usable`.
* `NoFailurePoint h ch`: `ch.x ^ n ≠ 1`, no LogUp denominator `f_j(x) + β` is zero, `ch.x3` is no
  opening point.

The fields have no `H` or `E`, so the messages cannot be computed by the honest prover from the
challenges inside `honestMsgs`. `IdentitiesHold` is therefore a fixed-point condition: the scalars
`h` carries are the values at the challenges derived from `h`'s own messages. This is not an
error in the type: the Fiat-Shamir prover computes such an `h` round by round. Layer F must show
that one exists (rule V1) by building it from the prover.

### 2.5 The game fields (layer G)

The Reference instance `refProtocol vkOf E F C : Game.ChainProtocol (Fr p)` has: `S :=
Array (Fr p)`; `M` the messages of a round; `X` their representations (`Rep`); `k` the number of
squeezes; `block` A's absorbed block (`Abstract/Chain.lean` : `blocks`); `accepts` the record's
`AbsAccepts` (through T1) or `verify` on the wire form; `extract` Core's `extract`; `rel`
`Satisfied`; `bad` the constructors of §2.2 for the round; `errPoly` §2.3; `valid τ m e := e`
represents `m` under `τ`; `diff` the difference of two representations. Then `Prover C N Q :=`
algebraic strategies `Setup → Strat …` with `Q` queries; `ksExperiment :=` the win count of
`Game/Experiment.lean` divided by `|F|·2^(256(Q+k))`; `rounds C := k`; `roundError C F N :=
mult·dmax / 2^256`; `chainError Q k := (Q + k)² / 2^256`; `rootAdvantage A :=` the count of
`rootWins … (reduce P toF A)` divided likewise.

## 3. The chain of each headline (F2)

Notation: **[proved]** (no `sorry`), **[open]** (stated, `sorry`, with its owner), **[missing]**
(not stated anywhere), **[in flight]** (in a wave-2 patch not merged at 51397ee1).

### 3.1 T1, `Statements.Refinement (ofLayers pend)`

Unfolded: `refinement_ofLayers_iff` **[proved]**. Assembled: `refinement_ofLayers_of hw hc`
**[proved]** from two links:

| Link | Statement | Status |
|---|---|---|
| T1 → | `refinement_mp_ofLayers` (`Assembly/Layers.lean`) | **[proved]** from A0 and A's `verify_refines_abs` |
| A's `verify_refines_abs` | `Abstract/Refinement.lean` | **[open]** at 51397ee1 (layer A); **[in flight]** in A-wave2: proof written, resting on eleven new `sorry` row lemmas (`run_reads`, `challenge_eq_open`, `queries_row`, `opening_rows`, `pairing_row`, …) and on `challenge_eq` |
| A0 `WideInputsRejected` | with `2^31` inputs or more, `verify` never accepts (`EnvOk`, Core `KeyShape`) | **[missing]**. Proof idea: the `i32` window of `readAlgebra` (`verifier.rs:370`) is shorter than the inputs and the slice at `:947` panics; the main package's `Proofs/Algebra` walk has the window lemma |
| T1 ← `AbsRefinesVerify` | scheduled messages accepted by `absAccepts` under the chain's challenges are accepted by `verify` | **[missing], false today** (§4.1) |

### 3.2 T2, `VerifierComplete`

`verifierComplete_of_refinement h1 hh` **[proved]**: T1 and `HonestAccepted` give T2. T1's
right-to-left half is false today (§4.1), so this route waits for O3.2. A direct route, without
T1, proves `verify … (msgsWire E (honestMsgs h τ)) = .ok ()` from the honest run and the main
package's run lemmas. Links of `HonestAccepted` **[missing]**, by layer:
* F: §2.4's definitions, and the slot condition (`honestMsgs` follows the schedule by
  construction).
* A: `lagrange`, `identities` (A-wave2's own formulas) equal the honest values.
* B: the honest quotient makes the linearisation claim true (B-wave2's
  `quotientCheck_of_linearization`, **[in flight]**, read backwards).
* C: `Permutation/Rows.lean` : `exists_rowIdentities` **[proved]** gives the honest products.
* D: `Logup/Bridge.lean` : `lookup_block_complete` **[proved]**, and `Sound.lean` :
  `rowIdentities_exists` **[proved]**.
* E: `Opening/Rounds.lean` : `opening_complete` **[proved]**.

### 3.3 T3, `SoundCore`, and its corollaries

Corollaries, for every record: `soundCoreReference_of_soundCore` (T3 for `Reference.verify`)
**[proved]**, `contractSoundCore_of_soundCore` (T7) **[proved]**.

The chain of T3 for `ofLayers`. Fix the hypotheses of T3: `EnvOk`, `DeltaOf`, `SrsOf`, `KeyOf`,
`inst.size ≤ C.n`, `verifyVia zeroSafePartials … (msgsWire E ms) = .ok ()`, and `ρ`.

| # | Link | Status |
|---|---|---|
| S0 | the zero-safe verifier rejects `2^31` inputs or more (A0 for `verifyVia zeroSafePartials`; T3's `inst.size ≤ C.n` does not give `< 2^31` when `k ≥ 31`) | **[missing]** |
| S1 | zero-safe refinement: acceptance gives `Abs.AcceptsZS` on the parsed proof under `Abs.challenges` | **[missing]**: A's `verify_refines_abs` is for `verify`; the zero-safe twin is A's (chapter A, A-wave2 names it) |
| S2 | the polynomial environment of `ρ` interpolates `extract …` | **[in flight]** B-wave2 : `extractEnv`, `interpolates_extractEnv_of_keyOf`; **false for some keys** (§4.2) |
| S3 | opening: every claimed value is the committed polynomial's value at its point, or `x1` … `x4` is bad, or `errPoly ≠ 0 ∧ errPoly.eval τ = 0` | E `Opening/Guard.lean` : `opening_sound` **[proved]** given `DescribesRun`; `phases_spec` **[open]** (E, with C10); `Grouped.ofRun` **[missing]** (E) |
| S4 | the linearisation: gates and trash hold, the permutation and lookup identities vanish on the rows, or trash, `y` or `x` is bad | B `Vanishing/Quotient.lean` : `vanishing_layer_sound` **[proved]**; its hypotheses `hlin` and `hcheck` from S1 and S3: B-wave2's `partiallyEvaluateIdentities_eq`, `quotientCheck_of_linearization` **[in flight]** |
| S5 | permutation: copy constraints, or `β`, `γ` bad | C `Permutation/Polys.lean` : `perm_sound_polys` **[proved]**; `Bridge.lean` : `expressions_eq_eval` **[open]** (C, C8); Core → C adapter (cells, `Equiv.Perm` from `σ`) **[missing]** (F) |
| S6 | lookups: every lookup holds, or `θ`, `β` bad | D `Logup/Sound.lean` : `lookups_sound` **[proved]**, `atMost_iUnion_lookups` **[proved]**; row reading of `lookupPolys` **[missing]** (D) |
| S7 | `Satisfied` from S4 to S6 (gates on all `n` rows, copies, lookups on the usable rows, trash) | **[missing]** (F): one structure literal, given the adapters |
| S8 | `BadChallenge` from the bad cases of S3 to S6 | **[missing]**: §2.2 |
| S9 | `Outcome` from S3, S7, S8 | **[missing]** (F): case split |

### 3.4 T4, `KnowledgeSound`, and T4′

`knowledgeSoundPlain_of_knowledgeSound` (T4′ from T4, every record) **[proved]**. The chain of
T4 for `ofLayers`:

| # | Link | Status |
|---|---|---|
| G0 | `Game/Experiment.lean` : `ks_bound` | **[proved]** from `ks_count`, `card_badHit_le`, `card_coll_le`, all three **[open]** (G; G-wave2 proves parts of them, **[in flight]**) |
| G1 | the Reference instance `refProtocol` (§2.5) | **[missing]** (G, F) |
| G2 | `Laws.block_inj` | from A's `blocks_injective` **[proved]** (`Abstract/Chain.lean`) |
| G3 | `Laws.init_size`, `init_prefix` | **[missing]**, small (the chain's first block) |
| G4 | `Laws.core`: on valid representations, acceptance gives `rel ∨ bad ∨ root` | T3 (§3.3) |
| G5 | `Laws.pairing`, `errDeg`, `diff_root` | **[missing]**: `errDeg` from B-wave2's degree lemmas and E; `diff_root` from `commit_eq_iff` (E `Opening/Pairing.lean`, **[proved]**) |
| G6 | `Laws.bad_count` and `hb`: every constructor of §2.2 is `AtMost dmax` | the layers' counts (§2.2), **[proved]** each; their maximum and union **[missing]** |
| G7 | `hf`: digest fibres `AtMost mult` | **[missing]** (G: `digestMult`) |
| G8 | arithmetic: the count bound divided by `|F|·2^(256T)` is the right-hand side of T4 | **[missing]** (F) |

### 3.5 T5

`Assembly/T5.lean` : `t5` **[proved]**.

### 3.6 T6, `IvcDepthBounded`

`Assembly/Ivc.lean` : `ivcDepthBounded_of_ivc` **[proved]** from H's `ivc_depth_bounded`
**[proved]**. In it, T6's `LevelSound j` is level `j`'s knowledge bound (`levelSound`: the
Reference verifier at level `0`, the inner verifier below), and `EnforcesFold j` is the bound on
level `j`'s bad fold (`foldBound`). The circuit's enforcement of the fold is the parameter `S :
IvcCircuitSpec`. Open links:
* H1 **[missing]**: `foldBound` from `S` and T5. The fold's scalar `r` comes from the circuit's
  sponge, and T5 counts the bad `r`. This is the random-oracle heuristic inside the circuit
  that T6's text names.
* H2: `levelSound 0` from T4 at the top level; below the top, decision S10 keeps it a
  hypothesis.

### 3.7 T7

`contractSoundCore_of_soundCore` **[proved]** (every record): `ZeroSafe.Accepts` unpacked,
`readMsgsVia_scheduled` gives the messages, then T3.

### 3.8 T8

* `JointWitness` reads no field of the record: layer I (`Witness/`), **[open]** there.
* `KnownSecretForgery L`: `knownSecretForgery_of_challengeFree` **[proved]** (every record). One
  accepted proof of a challenge-free circuit whose instance has no satisfying assignment at
  `#[]` gives the forgery, whatever the record's challenges. The forged instance is layer I's
  (`Witness/ForgeAccept.lean` : `forged_accepts_lit`, `Witness/SrsForge.lean`). Missing there:
  `KeyOf`, and the unsatisfiability of the forged instance.

### 3.9 All

`all_of_parts` **[proved]** (every record). T1, `HonestAccepted`, T3, T4, `JointWitness` and
`KnownSecretForgery` give `Statements.All`.

## 4. What is false or vacuous once the record is filled

### 4.1 T1 is false with layer A's `Abs.Accepts` (right to left)

*Found by* reading the fields of `Abs.Accepts` (`Abstract/Accepts.lean`, at 51397ee1 and in
A-wave2) against the checks of the Reference verifier, while checking `AbsAccepts` against V4.
The commitments of `V.sets` occur in no field except `finalCom`. `queries` and `grouped`
constrain only the points of the claims. `fEval` takes its interpolants `rs` existentially.

Counterexample. Take a run that `verify` accepts, with messages `ms`, values `V` and challenges
`ch`, and with `ch.x3 ≠ τ` (true except for one value of `x3`). Replace the last message `π` by
any `π' ≠ π`. No challenge is squeezed after `π`, so `ch` does not change.
* `verify` rejects. Its pairing equation is `(τ − x3)·π = C_fin − v·g₁`, and `C_fin`, `v`
  depend on `π` through nothing, so the equation has one solution `π`.
* `absAccepts` accepts. Keep `V` but change the first commitment of the first set of `V.sets` by
  `(τ − x3)·(π' − π)`. Its weight in `finalCom` is `1·1` (the zeroth `x4` weight and the
  zeroth `x1` weight, both `1` when `truncate nb 1 = 1`). So `finalCom` moves by the same amount
  and `pairing` holds for `π'`. No other field reads `V.sets`' commitments.
So `π'`'s wire form satisfies T1's right-hand side and not its left. In the same way, any
scheduled message list whose challenges avoid the excluded points is accepted by `absAccepts`.
Not formalised: it needs an accepted run, which is under `Witness/`, which is not built here.
Chapter A (A-wave2) records the same gap ("rows M8 to M9e do not tie `V.sets` to the proof").
Fix: O3.2, tying each claim's commitment and value to the parsed proof and the key.

### 4.2 `extract` permutes the advice columns of some keys, so T3 is false there

*Found by* comparing Core's `extract` (`Core/Key.lean:249`) with the order of the messages
(`Midfall/Gen/Plan/Schedule.lean` : `commitReads`, then `phaseColumns`). `extract` reads advice
column `c` from message `c`. The messages give the advice commitments phase by phase, in
column order inside a phase. The two orders agree exactly when the key satisfies
`VerifyingKey.WellFormed.advicePhaseColumnOrder` (`Midfall/Reference/Exec/VerifyingKey.lean:227`).
`KeyOf` does not require it: neither `KeyShape` nor `TraceKey` has it.

Counterexample shape. Two advice columns with `adviceColumnPhase = [1, 0]` and one challenge in
phase 0, so message 0 is column 1. Take a gate that is not symmetric in the two columns, and an
honest proof with challenges outside the bad sets. Then `extract` swaps the columns, the
extracted table fails the gate, `BadChallenge` is false, and `errPoly = 0` (the opening is
honest). T3's `Outcome` is false. B-wave2's `extractEnv` reads `Reps.poly` the same way. Fix
(proposal F-3): add `advicePhaseColumnOrder` to Core's `KeyShape` (preferred: it is decidable
and holds for the generator's keys), or have `extract` read column `c` at its position in the
schedule.

### 4.3 `rootAdvantage A` has no environment

*Found by* filling §2.5. G's root game is played against the reduction
`reduce P toF A`, and `P` is the Reference instance, which depends on `vkOf`, `E`, `F`.
`rootAdvantage : Prover C N Q → ENNReal` receives none of them. If `Prover C N Q` is the type of
strategies alone, `rootAdvantage A` must take a supremum over environments. An adversary that
also breaks the root game for a toy environment (a toy pairing, rule V7) then makes the
right-hand side of T4 at least 1, so T4 says nothing.

There are two ways out.
* Adapter, no statement change: `Prover C N Q := Σ (target : env), Strat …` and
  `ksExperiment vkOf E F A := if A.target = (vkOf, E, F) then win else 0` (classical). T4 at the
  matching target is the intended bound, and at the others it reads `0 ≤ …`.
* Proposal F-1: give `rootAdvantage` the arguments `vkOf E F`, as `ksExperiment` has them.
  Cleaner. Recommended.

### 4.4 `BadChallenge` and `errPoly` have no `numBits`

*Found by* filling §2.2. With `F.truncatedChallenges`, layer E's weights for `x1` and `x4`, the
cut of `x3`, and `batchErr` read `E.field.numBits`. The types of `BadChallenge` and `errPoly`
receive neither `E` nor a `FieldConsts`, and `EnvOk` does not pin `E.field`. A union over every
`numBits ≤ 256` would be sound but would multiply the count of three rounds by 257. Proposal
F-2: add to Core's `EnvOk` the field `E.field.numBits = Nat.size p` (`NUM_BITS` of a prime field
is its bit length: 255 for BLS12-381's `Fr`). The alternative is to give the two fields `E`
(then `Outcome` passes it).

### 4.5 Checked and not a problem

* `honestMsgs` has no `H`, `E` (§2.4): `IdentitiesHold` carries the fixed point. Layer F must
  show that one exists (V1).
* `schedule` has an `inst` argument that the Reference's schedule does not read: harmless.
* `KnownSecretForgery` reads only `L.challenges`, which is filled: it is a statement about the
  real chain.

## 5. Statement changes asked for

| # | Change | Why | Effect |
|---|---|---|---|
| F-1 | `Layers.rootAdvantage : … → (Fr p → VerifyingKey) → VerifierEnv → Features → Prover C N Q → ENNReal`, and T4, T4′ pass `vkOf E F` | §4.3 | T4 meaningful without the adapter |
| F-2 | `EnvOk.numBits : E.field.numBits = Nat.size p` (or `E` in `BadChallenge`, `errPoly`, `Outcome`) | §4.4 | `BadChallenge`, `errPoly` definable with the counts the layers prove |
| F-3 | `KeyShape.order : advicePhaseColumnOrder` (or `extract` by schedule position) | §4.2 | T3 true for every key `KeyOf` admits |
| (none) | T1: no change; `inst.size < 2^31` is a conjunct of `absAccepts`, and A0 is a lemma | §1 | — |

## 6. Work breakdown

| Item | Statement | Owner | Size | Status |
|---|---|---|---|---|
| F1 | `Layers.ofLayers` with four fields filled | F | — | **done** |
| F3 | `refinement_ofLayers_iff`, `refinement_mp_ofLayers`, `refinement_ofLayers_of`, `verifyVia_zeroSafe_of_verify`, `soundCoreReference_of_soundCore`, `contractSoundCore_of_soundCore`, `knowledgeSoundPlain_of_knowledgeSound`, `verifierComplete_of_refinement`, `knownSecretForgery_of_challengeFree`, `all_of_parts`, `ivcDepthBounded_of_ivc` | F | — | **proved** |
| A0, S0 | `WideInputsRejected`, and its zero-safe twin | A or F | 80 lines | missing |
| S1 | zero-safe refinement to `Abs.AcceptsZS` | A | large | missing |
| O3.2 | tie the claims of M8 to M9e to the proof (§4.1); then `AbsRefinesVerify` | A | large | missing |
| S5a | Core → C adapter (cells, `Equiv.Perm` of `σ`) | F | 150 lines | missing |
| S6a | row reading of `lookupPolys` | D | medium | missing |
| S7, S9 | `Satisfied` and `Outcome` from the layer results | F | 100 lines | missing |
| BC | `BadChallenge` inductive (§2.2), after F-2 | F | 80 lines | waits for F-2, `Grouped.ofRun` |
| EP | `errPoly` (§2.3) | E, F | small | waits for `Grouped.ofRun` |
| HR | `HonestRun` and the three honest fields (§2.4), and an existence lemma | F | large | missing |
| G1 to G8 | Reference `ChainProtocol` and its laws (§3.4) | G, F | large | missing |
| H1 | `foldBound` from `S` and T5 | H | medium | missing |
