# Proposed statement changes, for the owner to approve or veto

The orchestrator of [DELEGATION.md](DELEGATION.md) writes here every change to a frozen Lean
statement (theorem statement, definition, structure, `variable` line) before applying it. The
owner marks each entry **approved** or **vetoed**. Only an approved entry is applied, after
which the baseline is recorded again with `python3 formal/security/tools/freeze.py record`.

Each entry: id, date, file and declaration, the current text, the proposed text, why (a
counterexample if the statement is false, or the mismatch if it cannot be instantiated), which
headline of `Statements.lean` it affects, status.

(No entry yet.)

## C1. A sharper count for `x2` (proposed 2026-12-27, approved the same day)

- **File and declaration:** `security/MidfallSecurity/Opening/Rounds.lean`, the definition of
  `bad2` and the statement `atMost_bad2`.
- **Now:** `bad2` is a union over every point with a false batched claim (`∃ i, ∃ z ∈ Γ.pts i, …`),
  and `atMost_bad2` bounds it by `Γ.allPts.card * (Γ.m - 1)`.
- **Proposed:** define `bad2` from one witness chosen as a function of what is fixed before `x2`
  (for example the least false pair in a fixed order), and state `AtMost (Γ.bad2 w1) (Γ.m - 1)`.
- **Why:** BDFG's argument (Claim 3.2) and GWC19 Claim 4.6(2) give `sets − 1` for one witness,
  and one witness is enough: at a chosen false point the `f` term vanishes. SPEC §6.3 says
  `sets − 1`. Found by the paper check (research/14-paper-check.md §9.1).
- **Affects:** no headline. T4's per-round term uses the largest count, which is `x3`'s. A
  strengthening, not a weakening.
- **Status:** approved by the owner 2026-12-27; applied by layer E the same day (`witness2`, `bad2` from one chosen witness, `atMost_bad2 : AtMost (Γ.bad2 w1) (Γ.m - 1)`; `step2` re-proved). Merged.

## C2. T3's error polynomial must not depend on the secret (proposed 2026-12-27, approved the same day)

- **File and declaration:** `security/MidfallSecurity/Statements.lean`, the field
  `Layers.errPoly` and the definition `Outcome` used by `SoundCore`, `SoundCoreReference` and
  `ContractSoundCore`.
- **Now:** `errPoly` takes `τ` as an argument. Filled with `fun … τ … => X - C τ`, the third
  disjunct of `Outcome` ("`errPoly ≠ 0` and `τ` is a root of it") holds for every run, and T3
  becomes true for any input: vacuous.
- **Proposed:** `errPoly` takes the polynomials of the coefficients (`Reps.poly`), the key, the
  public inputs and the challenges, and not `τ`. Since `Reps τ N ms` mentions `τ` in its type,
  the field takes the list of polynomials `(ms.length → Option (Fr p)[X])` in place of `ρ`, and
  `Outcome` applies it to `ρ.poly`.
- **Why:** the root disjunct is meaningful only if the polynomial is fixed before `τ` is used,
  as in GWC19 Lemma 2.2. Found by layer E, whose own `opening_sound` had this defect (C3), and
  then by checking the headline for the same pattern.
- **Affects:** T3, T3 for `Reference.verify`, T7. A strengthening.
- **Status:** approved by the owner and applied, 2026-12-27 (main session).

## C3. `opening_sound` and `opening_sound_of_guard` are vacuous (proposed 2026-12-27, approved the same day)

- **File:** `security/MidfallSecurity/Opening/Guard.lean`.
- **Now:** the conclusion holds for any queries, run, `τ` and `N ≥ 1`, with no hypothesis on the
  run: its root disjunct `∃ E ≠ 0, deg E ≤ N ∧ E(τ) = 0` is met by `E = X − C τ`, and `Γ`, `u`
  are existentials chosen after the challenges. Layer E proved this in a scratch file.
- **Proposed** (chapter E §7.2): tie `Γ` and `u` to the run, and name the run's residual as the
  polynomial in the root disjunct, built from the coefficients only.
- **Affects:** no headline directly; the assembly (layer F) must not use these two theorems as
  stated. A strengthening.
- **Status:** approved by the owner 2026-12-27; applied by layer E the same day: `opening_sound` and `opening_sound_of_guard` take `(Γ) (hΓ : DescribesRun … Γ)` (Γ tied to the run, `u = runU b Γ.m`), and the root disjunct names the run's residual `Γ.residual …`, no existential, no `τ`. `opening_sound_core` changed with them. Merged.

## R1. Phase 1, layers A, D and E: stand-ins replaced by Core (applied 2026-12-27 under S16)

Rename-only changes, checked by the main session in the freeze report and applied.

- Removed stand-ins, now Core's definitions: `Abstract/Local.lean` `SrsOf`, `Challenges`, `EnvOk`;
  `Piop/Logup/Local.lean` `AtMost`, `AtMost.mono`, `AtMost.union`, `AtMost.biUnion` (word for
  word Core's); `Opening/Local.lean` `commit`, `SrsOf`, `batchWeights`, `batchErr`.
- Three statements adapted because Core's `Challenges.user` is an `Array` where the stand-in had
  a `List`: `Abs.Accepts` (`ch.user.toArray` → `ch.user`), `Abs.challenges` (`.toList` dropped),
  `challenge_eq` (`ch.user` → `ch.user.toList`). Same meaning.
- Layer H (merged after the others): `Accumulator/Local.lean` `batchWeights`, `batchErr`,
  `batchErr_powers` removed; Core's compiled `batchErr` uses the same `Fin n` / `getD ↑j`
  indexing, so the meaning is the same.
- Layer B: `Piop/Vanishing/Local.lean` `Circuit`, `Assignment`, `Circuit.n`, `Circuit.denote`,
  `instTable` and `Gates.lean` `noSimple`, `linearIn` removed, Core's used under the same names;
  `Circuit.tables` changed only by `instTable` → `instCol`, whose definitions are word for word
  the same (checked). Layer B's own `SelectorsLinear` kept: Core's is on `Circuit (Fr p)` and also
  constrains lookups and trash; `selectorsLinear_of_core` proves Core's implies B's.
- Layer C: `Piop/Permutation/Local.lean` `AtMost` and `AtMost.mono` removed, Core's used (same
  body and statement). Layer C's `PermutationOk` on cells kept: Core's is on a whole circuit; the
  link between the two is part of O3.1.
- Kept, because Core's differs in meaning: layer A's `KeyShape` (Core's is stronger; see the
  note in chapter A on `TraceKey.rows`), layer D's `SelectorBoolean` and `CountsInject` (per
  lookup, where Core's are per circuit), layer E's `weight`, `x3Of`, `fibreMax`.

## C4. `card_truncate_fibre_le` is false for `numBits > 512` (proposed 2026-12-27, approved the same day)

- **File:** `security/MidfallSecurity/Core/Sampler.lean`, the statement `card_truncate_fibre_le`
  and the definition `truncMult`.
- **Now:** the fibre bound `truncMult p numBits` assumes the cut keeps `⌈numBits/8⌉` bytes, but
  the representation has 32 bytes, so at most 256 bits are kept.
- **Counterexample** (proved in Lean as `not_card_truncate_fibre_le`): `numBits = 520`, a prime
  `2^256 < p ≤ 2^257`, `c = 0`: `truncMult = 1`, yet `0` and `2^256` both cut to `0`. Found by
  the Core agent while proving it, and independently by layer H.
- **Proposed:** clamp the width in `truncMult` (`min b 32` bytes); `atMost_truncate_fibre`
  (proved) is then the theorem. Alternative: add `p ≤ 2^256`. True as it stands when the cut
  is at most 32 bytes or `p ≤ 2^256` (`card_truncate_fibre_le_of`), which covers the deployed
  `numBits = 255` on BLS12-381.
- **Note on the port:** where the Rust slice would panic for such a width, the Lean port clamps.
  Not reachable with the deployed parameters; recorded for the refinement (layer A).
- **Affects:** no headline uses it today. A correction.
- **Status:** approved by the owner 2026-12-27; applied by the Core agent the same day (`truncMult` capped at 32 bytes; `card_truncate_fibre_le` proved; `not_card_truncate_fibre_le` restated with the uncapped count written out). Merged.

## C5. T5 (`Statements.DeferredCheckSound`) is false as stated (proposed 2026-12-27, approved the same day)

- **File:** `security/MidfallSecurity/Statements.lean`, `Statements.DeferredCheckSound`.
- **Now:** for any accumulators, a bad set of size `batchErr accs.size` outside which a passing
  fold implies every input passes.
- **Counterexample 1** (layer H): no fixed bases; `a₀` with left bases `#[1,1]`, left scalars
  `#[1]`, right `#[1]`, `#[1]`; `a₁` with left bases `#[]`, scalars `#[0]`, right empty. Each
  input's `check` panics (sizes differ), but the fold is well sized, evaluates to `1` and passes
  for every `r`. So the bad set must be all of `Fr p`, more than `batchErr 2` whenever
  `batchErr 2 < p`.
- **Problem 2:** `numBits` is quantified inside, but the bound cannot depend on it: with a small
  `numBits` the truncated weight takes few values, and the count of bad `r` grows.
- **Proposed:** add the hypotheses layer H's proved theorem uses: each input is well sized
  (`WellSized`: bases and scalars of equal length on both sides), the names of the fixed bases
  are in `fixedBases` (`NamesIn`), and `truncate 1 = 1`; and let the bound depend on `F` and
  the cut (`batchErr F fc accs.size`, as in Core). Layer H's `Accumulator.deferredCheckSound` is
  then exactly the new headline, with no `sorry` in its closure (checked with `#print axioms`).
- **Why this is honest:** in the deployed recursion the accumulators come from verified proofs,
  whose shape the circuit fixes, so well-sizedness holds; an input that panics alone is not one
  the recursion produces. T6 must then carry well-sizedness through each level (layer H's
  `ivc_depth_bounded` does).
- **Affects:** T5, `Statements.All`. A correction of a false statement.
- **Status:** approved by the owner and applied, 2026-12-27 (main session).

## C6. `exists_trash_poly` is false for `n = 0` (proposed 2026-12-27, approved the same day)

- **File:** `security/MidfallSecurity/Piop/Vanishing/Trash.lean`, `exists_trash_poly`.
- **Counterexample** (layer B): over ℚ, `ω = 2` is a primitive 0-th root of unity, `TrashHoldsOn
  env τ 0` holds vacuously, and the conclusion asks for `t.natDegree < 0`.
- **Proposed:** add `(hn : 0 < n)`. Deployed keys have `n ≥ 1` (Core's `KeyShape`, `TraceKey.rows`).
- **Affects:** nothing else uses it. A correction.
- **Status:** approved by the owner 2026-12-27; applied by layer B the same day, and `exists_trash_poly` proved. Merged.

## C7. T10 (`Statements.NoPanic`) is false as written (proposed 2026-12-27, approved the same day)

- **File:** `security/MidfallSecurity/Statements.lean`, `Statements.NoPanic`.
- **Now:** for every key with `KeyShape`, every `inst` and every `π`, `verify` never returns
  `Fault.panic`, for every hash `H`.
- **Counterexamples** (SPEC §10.7a, research/15-panic-sites.md): a proof with a lookup input
  evaluation `−β` (site `logup.rs:460`, event A1); `inst.size ≥ 2^31` (site `verifier.rs:370`);
  a hash with `x3` equal to an opening point (site `kzg/mod.rs:479`). And 21 sites that `KeyShape`
  does not exclude but Core's key conditions do.
- **Proposed:** keep the statement as a statement *about which panics remain*, so the finding
  stays visible: for `EnvOk E F`, the key conditions of `KeyOf` that concern the key alone (shape,
  `QueriesConsistent`, query and fixed-commitment bounds, `permQueried`), and `inst.size < 2^31`,
  `verify E H F params vk inst π = .error (Fault.panic site)` implies
  `site = "proofs/src/plonk/logup.rs:460" ∧ A1 holds on the run` or
  `site = "proofs/src/poly/kzg/mod.rs:479" ∧ x3 is one of the opening points`.
  The second disjunct is a hash event and is counted with the other bad challenges.
- **Why not weaken it away:** a hypothesis "A1 does not happen" would hide a denial of service
  that any prover can trigger. The proposed form proves that these are the only ones.
- **Affects:** T10, `Statements.Code`. A correction of a false statement.
- **Status:** approved by the owner and applied, 2026-12-27 (main session).

## C8. `expressions_eq_eval` is false when `b ≥ n` (proposed 2026-12-27, approved the same day)

- **File:** `security/MidfallSecurity/Piop/Permutation/Bridge.lean` (the bridge from the Reference's
  permutation expressions to the polynomial side), `expressions_eq_eval`.
- **Now:** `lActive` sums over the rows `u + 1 .. n`, the hypothesis `hlBlind` over `n − b .. n`;
  the two differ when the number of blinding rows `b` is at least `n`.
- **Counterexample** (layer C): `n = 1`, `b = 1`, degree 3, one advice column queried at rotation
  0, `col = σ = 0`, `z = 1`, `β = x = 1`: the Reference's product entry is 1, the polynomial
  side's 0.
- **Proposed:** add `(hb : b + 1 ≤ n)`. Core's `KeyShape` already requires `b + 1 < n`, so the
  deployed keys satisfy it.
- **Affects:** the permutation layer's bridge only. A correction.
- **Status:** approved by the owner 2026-12-27; being applied by the layer's agent.

## C9. T8's joint witness should use every argument (proposed 2026-12-27, approved the same day)

- **File:** `security/MidfallSecurity/Statements.lean`, `Statements.JointWitness`.
- **Now:** an existential over the circuit: some environment, key, circuit, inputs and messages
  meet every hypothesis of T3/T4 and are accepted. Layer I proved it at `p = 7681` with the
  gate-only circuit (`Witness/CoreToy.lean`, `gate_jointWitness`).
- **Problem** (layer I, check V2): the gate-only circuit has no permutation, lookup or trash
  argument, so T8 as stated does not show that the hypotheses about those arguments
  (`PermutationOk`, `LookupSelectorsBoolean`, the trash part of `SelectorsLinear`) can be met
  together with acceptance.
- **Proposed:** add to the conjunction that the circuit has at least one permutation column, one
  lookup and one trash argument. Layer I's joint key (`Witness/Full.lean`, accepted by the kernel
  in `FullAccept.lean`) is the intended witness; what is left is `KeyOf` for it (W3.3 for the
  `csWith` circuits).
- **Affects:** T8, `Statements.All`. A strengthening.
- **Status:** approved by the owner and applied, 2026-12-27 (main session).

## Applied forms of C2, C5, C7, C9 (2026-12-27, main session)

- **C2.** `Layers.errPoly` now takes `(N : ℕ) → (ms) → (ℕ → (Fr p)[X]) → Challenges → (Fr p)[X]`:
  no `τ`, and the polynomials behind the points in place of `ρ`. `Outcome` applies it to
  `ρ.poly`. The docstring says what the type cannot exclude (recovering `τ` from group elements
  noncomputably), which the vacuity review checks on `Layers.ofLayers`.
- **C5.** `Statements.DeferredCheckSound` takes no parameter; it is layer H's form, with
  `Accumulator.WellSized`, `Accumulator.NamesIn`, `truncate fc.numBits 1 = 1`, and the bound
  `batchErr F fc accs.size` (Core). `Statements.All` lost its `batchErr` parameter. Proved:
  `Assembly/T5.lean`, `t5`, no `sorry` in its closure.
- **C7.** `Statements.NoPanic`: `EnvOk E F`, `KeyOf C F τ N vk` for some circuit (stronger than
  the survey's narrowest list, noted in the docstring), `inst.size < 2 ^ 31`; conclusion: a panic
  is at `proofs/src/plonk/logup.rs:460` or `proofs/src/poly/kzg/mod.rs:479`. The site only, not
  the event that fires it: the events are characterised elsewhere (`linearize_panics_iff`).
- **C9.** `Statements.JointWitness` adds `0 < C.cs.permutation.columns.size`,
  `0 < C.cs.lookups.size`, `0 < C.cs.trashcans.size`. The gate-only witness now proves
  `Witness.JointWitnessAnyCircuit` (the old form, kept in `Witness/CoreToy.lean`), not T8.

## C10. `phases_spec` needs "labels cover points" and must name the run's grouping (2026-12-27; accepted by the main session under S20, owner may veto)

- **File:** `security/MidfallSecurity/Opening/Guard.lean`, `phases_spec`.
- **Now:** it concludes `∃ Γ u, …`, which cannot name the run's grouping, so the restated
  `opening_sound` (C3) cannot be fed from it; and `buildQ` drops terms of a `Linear` commitment
  that have no label, so the intended statement is false without a hypothesis.
- **Change:** add `(hlab : ∀ k, LabelsCover queries[k].commitment)` and conclude
  `DescribesRun … (Grouped.ofRun …)`. Found by layer E (chapter E §7.3).
- **Obligation it creates:** the assembly must prove `LabelsCover` for the verifier's queries
  from `KeyOf` and the run. If that fails, the hypothesis is excluding real runs, and the main
  session reverts this change and reports it.
- **Status:** accepted 2026-12-27 by the main session (S20); being applied by layer E.
