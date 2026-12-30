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
- **Status:** approved by the owner 2026-12-27; applied by layer C the same day, and `expressions_eq_eval` proved (no further hypothesis needed). Merged.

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

## C11. `MismatchAt` must be in a real round (2026-12-27; accepted by the main session under S21, owner may veto)

- **File:** `security/MidfallSecurity/Game/Experiment.lean`, `MismatchAt` (used by `Mismatch`,
  `RootEvent`, `candidate`, `ks_count`).
- **Defect** (layer G): `vQuery o j` defaults to the empty byte string for `j ≥ k`, so
  `MismatchAt` holds at `j = k` whenever the adversary hashed the empty string with a value that
  differs from `es[k]`; `QValid` says nothing for empty bytes, so that value need not be valid and
  the difference need not be a root. `candidate` picks a witness with `Classical.choose` over all
  of them, so when a genuine mismatch (round `< k`) and this spurious one coexist, `rootWins`
  depends on the choice. Concrete instance: `F = ZMod 2`, `k = 1`, `X = Fin 3`, valid `e < 2`,
  `bad = univ` iff `es.take 1 = [0]`, `errPoly = 0` if `es[0] = 0` else `X² − X`,
  `diff = X² − X` on valid distinct pairs else `0`; the adversary hashes block 0 with value 1,
  then the empty string with value 2, and outputs `es = [0, 0]`: it wins on every `ω`, never hits
  a bad set, rarely collides, and `rootWins` holds only if the choice picks round 0. So
  `ks_count` is unprovable as stated.
- **Change:** add the conjunct `t.1 < P.k` to `MismatchAt`. Under `¬ Coll` every witness below
  `k` is then genuine.
- **Affects:** T4's proof (layer G); the headline `Statements.KnowledgeSound` is untouched. A
  correction.
- **Status:** accepted 2026-12-27 by the main session (S21); being applied by layer G.

## C12. T1's abstract verifier leaves the opening claims free (2026-12-27; accepted by the main session under S22, owner may veto)

- **File:** `security/MidfallSecurity/Abstract/Accepts.lean`, rows M8, M9a, M9c of `Abs.Accepts`
  (and with them `queries_row`, `opening_rows` of the refinement cut).
- **Defect** (layer A, chapter A §9): the rows fix only the points of the opening claims. The
  claims' commitments and values (M8), what each point set batches (M9a) and the polynomials of
  `fEval` (M9c, no interpolation condition) are free. Counterexample: any scheduled `ms` whose
  rows M2–M7 have values and whose `x3` is no opening point; `V.sets := [(all claim points,
  [(C, [])])]`, `rs := [0]`, `C := τ·pi − x3·pi + V.v·g₁ − w·f_com` (`w` the second weight of
  `x4`): every field of `Abs.Accepts` holds whatever `pi` is. On `Witness/GateLit`'s
  `msgsBadEval` the verifier rejects while `Abs.Accepts` holds, so the T1 converse is false, and
  the forward direction says little about the opening.
- **Change:** (1) `V.queries = Formulas.claimsOf vk F ch pr linCom linEval` (the commitment by
  slot, the value by name); (2) `V.sets = Formulas.setsOf (queryShape vk F) ch.x V.queries`
  (grouping by slot and rotation, as `constructIntermediateSets` does); (3) `r_i` interpolates
  the `x1`-batched values of set `i`, with degree `< |S_i|`.
- **Affects:** T1 (both directions), and through `L.AbsAccepts` every headline stated on it. A
  strengthening of the abstract side: T1 then says what the opening checks.
- **When:** applied by layer A after the current refinement helpers land; the helpers of
  `queries_row` and `opening_rows` prove the strengthened conclusions as new lemmas meanwhile.
- **Status:** accepted 2026-12-27 by the main session (S22); applied in Step 1 (2026-12-29): `Formulas.claimsOf`, `Formulas.setsOf`, `Formulas.interp` and the three rows of `Abs.AcceptsZS` in the text below; `Abs.Proof` moved to `Formulas.lean` to break the import cycle; baseline recorded. The two `Refinement.lean` field proofs are temporarily `sorry` (W7.A1/A6/A7).

## C13, C14, C15. Three changes the assembly needs (2026-12-27; accepted by the main session under S23, owner may veto)

Found by layer F while filling `Layers.ofLayers` (chapter F §4).

- **C13 (F-1).** `Layers.rootAdvantage` gets the arguments `vkOf E F` that `ksExperiment` has,
  and T4, T4′ pass them. Without them the reduction's advantage is not tied to the key and the
  environment of the experiment, and T4 can be made meaningless.
- **C14 (F-2, second form).** `Layers.BadChallenge`, `Layers.errPoly` and `Outcome` take the
  environment `E`, so the bad sets can use the cut `E.field.numBits` that the layers' counts are
  proved for. The first form (pin `E.field.numBits = Nat.size p` in `EnvOk`) was not taken: it
  restricts `EnvOk` and could break the toy witnesses' `EnvOk` proofs.
- **C15 (F-3, second form).** Core's `extract` reads advice column `c` from the message at
  column `c`'s position in the schedule, not from message `c`. With message `c`, T3 is false for
  keys whose advice columns are not in phase order. The first form (add
  `advicePhaseColumnOrder` to `KeyShape`) was not taken: it could exclude the deployed key.
- **Status:** accepted 2026-12-27 by the main session (S23); C13 and C14 applied by layer F in
  `Statements.lean`, C15 by the Core agent.

## C16. T2 is false as stated: its hypotheses do not see the profile (2026-12-27; accepted by the main session under S24, owner may veto)

- **File:** `security/MidfallSecurity/Statements.lean`, the fields `IdentitiesHold`,
  `NoFailurePoint` of `Layers` and `Statements.VerifierComplete` (T2).
- **Defect** (T2 agent, chapter T2-completeness §1): `honestMsgs`, `IdentitiesHold` and
  `NoFailurePoint` never see `vk`, `F` or `E`, but the verifier's schedule depends on
  `F.outerSingleHCommitment` (one quotient limb when set, `csDegree − 1 ≥ 2` when not), which
  neither `EnvOk` nor `KeyOf` pins; so one honest message list fits one profile at most, and the
  other rejects for every hash. Since `H` is universally quantified, a hash can reproduce the same
  challenges under the other profile, so the hypotheses still hold there: T2 can only be vacuous.
  The honest `x1`, `x4` weights meet the same problem through `F.truncatedChallenges` and
  `E.field`.
- **Change:** `IdentitiesHold` and `NoFailurePoint` take `E F vk`; `NoFailurePoint` also takes
  `inst`; T2 gains `inst.size < 2 ^ 31`.
- **Status:** accepted 2026-12-27 by the main session (S24); applied by layer F in
  `Statements.lean` with C13 and C14. The T2 agent proved the corrected form
  (`Completeness/Stages.lean`, `verifierComplete'`) up to four stages.

## C17. T12 is vacuous as stated (2026-12-27; accepted by the main session under S25, owner may veto)

- **File:** `security/MidfallSecurity/Statements.lean`, `Statements.InputsBound` (T12) and
  `Statements.Code`.
- **Defect** (T11/T12 agent, chapter L-encoding §2.3; *found by* trying to prove it and noticing
  the right disjunct needs no run): the escape `∃ a b : Bytes, a ≠ b ∧ H a = H b` holds for every
  `H : Bytes → BitVec 256` by pigeonhole, so `inputsBound_any` proves the statement for every
  `digests`, a constant one included. Also, its conclusion `ms = ms'` is too strong (`pi` is read
  after the last squeeze, so it enters no hash input), and its size hypothesis is not needed: the
  chain absorbs the length (`verifier.rs:98`).
- **Change:** the collision is taken among the two runs' own hash inputs, the message lists follow
  the key's schedule, the conclusion is `ms.dropLast = ms'.dropLast`, the size hypothesis goes;
  and a second conjunct states the inputs-only form (any messages, both input arrays below `p`
  entries, equal digests give equal inputs or a collision among the runs' hash inputs).
  `Statements.InputsBound` and `Statements.Code` take `queries`:
  ```lean
  ∀ E H F vk, EnvOk E F → KeyShape vk F →
    ∀ inst inst' ms ms', ms.map Msg.slot = schedule vk F → ms'.map Msg.slot = schedule vk F →
      digests H E F vk inst ms = digests H E F vk inst' ms' →
        (inst = inst' ∧ ms.dropLast = ms'.dropLast) ∨
          ∃ a ∈ queries H E F vk inst ms, ∃ b ∈ queries H E F vk inst' ms', a ≠ b ∧ H a = H b
  ```
- **Proved:** both forms (`Code/InputsBound.lean`: `inputsBound_queries`, `inputsBound_inst`);
  `dropLast` is sharp (`queriesOf_eq_of_dropLast`); the schedule hypothesis is needed (`[g1 1,
  fr 0]` and `[fr 0, g1 1]` hash alike); unequal sizes align only for unscheduled lists with at
  least `p/4` messages before the first squeeze (a toy-field example, chapter L §3–§4).
- **Status:** accepted 2026-12-27 by the main session (S25); applied by layer F in
  `Statements.lean`, with C13, C14, C16.

## C12, text (2026-12-27, from the plan review, SECURITY-PLAN §7a.6 P1)

In `Abstract/Accepts.lean`, structure `Abs.AcceptsZS`, the fields `queries`, `linLast`, `grouped`
and `fEval` are replaced by:

```lean
  queries : Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some V.queries
  grouped : Formulas.setsOf ((queryShape vk F).map (·.1)) V.queries = some V.sets
  fEval : V.fEval = ((List.range V.sets.length).map fun i =>
      let S := V.sets.getD i ([], [])
      ch.x2 ^ i * (pr.qEvals.getD i 0 -
          (Formulas.interp (weights E F ch.x1 S.2.length) S).eval ch.x3) /
        ((S.1.map fun s => ch.x3 - s).prod)).sum
```

with `claimsOf`, `setsOf`, `interp` in `Abstract/Formulas.lean` as §7a.6 P1 describes them (no
Reference function on proof data, rule V4), guarded by `#guard` on the toy runs, and
`msgsBadEval` checked to fail the new rows. Applied by layer A (task W7.A1).

## C18. T1, T3, T3′, T7 assume fewer than 2^31 public inputs (P3; S26)

`Statements.Refinement`, `Statements.SoundCore`, `Statements.SoundCoreReference` gain the
hypothesis `inst.size < 2 ^ 31`; `Statements.ContractSoundCore` gains `ni < 2 ^ 31` unless
`ZeroSafe.Accepts` already bounds it. Layer F's `absAccepts` drops its conjunct and
`WideInputsRejected` goes. *Found by* the plan review (§7a.5 G7): the fact that would discharge
it inside the assembly holds only for keys that query the public-input column (research 15
§2.2). It excludes 64 GiB of calldata.

## C19. The bad sets are per round and their sizes are a headline (P5, second half; S26)

`Layers` gains `badSet` (by round: the messages and challenges before it, the coefficients'
polynomials, no `τ`) and `roundDegree`; `Layers.BadChallenge` becomes `∃ j, ch[j] ∈ badSet j
(prefix j)`; new headline `Statements.BadSetsSmall`: `AtMost (L.badSet … j …) (L.roundDegree …
j)` for every round and prefix, with the numbers of SPEC §6.3. *Found by* the plan review
(§7a.5 G5): with `BadChallenge := True` T3 holds trivially, and SPEC §7.3's `BadSetsSmall` was
never compiled.

## C20. T6 stated concretely (P9; S26)

`Statements.IvcDepthBounded` becomes the statement of `ivcDepthBounded_of_ivc` (layer F,
`Assembly/Ivc.lean`) with its event `IvcFails`, `foldBound` and `levelSound` unfolded, and the
hypotheses `IvcCircuitSpec`, `IvcEncodingOk`, `2 ^ 224 ≤ p`, `p < 2 ^ 256`, `1 ≤ d` and the
chain condition named. Replaces the placeholder whose event and predicates were parameters.

## C21. `Statements.All` goes; a headline file lists each theorem with its own binders (P10; S26)

At the toy group `Statements.All` is provable and says nothing about BLS12-381; at any other
group it is not provable, since T8 is an existence at the toy prime. `Assembly/Headline.lean`
states the universal headlines for every prime and admissible pairing, T8 at the toy group.

## C22. The run-level opening statements go once the abstract ones are proved (P11; S26)

`Opening/Guard.lean`: `phases_spec`, `DescribesRun` and the run-level `opening_sound` are
removed (or kept as corollaries) once `opening_rows` in the C12 form and `opening_abs` are
proved: the opening code is walked once, in T1. C10's `LabelsCover` is then discharged inside
`opening_rows` (`linearize_labelsCover`).

## C23. The nine link lemmas of `Witness/FullLit.lean` go (P12; S26)

They are in no headline's closure (T8 is proved without them, `Witness/FullCore.lean`), and
their kernel checks do not finish in the budget (layer I). Removed in one edit at the end, since
any edit to `FullLit.lean` rebuilds the six heavy witness modules.


- **Status of C20:** applied in Step 1 (2026-12-29): `Statements.IvcDepthBounded` is now the concrete statement of `Assembly/Ivc.lean:ivcDepthBounded_of_ivc` with `IvcFails`, `BadFold` (the body of `foldBound`), the zero and successor cases of `levelSound`, and the hypotheses `IvcCircuitSpec`, `IvcEncodingOk`, `G1CodecLaws`, `2^224 ≤ p < 2^256`, `1 ≤ d` and the chain condition named; `ivcDepthBounded_of_ivc` is proved at it; baseline recorded.
- **Status of C21:** applied in Step 1 (2026-12-29): `Statements.All`, `all_of_parts` and `all_ofLayers` removed; `Assembly/Headline.lean` is to list each headline with its own binders (task O7.Z1); baseline recorded.

## S18 (applied 2026-12-27, salvaged 2026-12-29)

- **File and declaration:** `Abstract/Local.lean` (local `KeyShape` and `KeyShape.ofCore` removed);
  `Abstract/Accepts.lean` (rows M2 to M6 replaced by the own formulas of `Abstract/Formulas.lean`,
  `Abs.AcceptsZS` split from `Abs.Accepts`, which adds the `denominators` field); `Abstract/*`
  restated in terms of Core's `KeyShape`.
- **Status:** decision S18, applied by layer A in wave 2 and salvaged in Step 0 on 2026-12-29;
  baseline recorded after Step 1.

## C24. T10's hypothesis `KeyOf` must carry the planner's query checks (proposed 2026-12-29)

- **File and declaration:** `security/MidfallSecurity/Statements.lean`, `Statements.NoPanic`
  (T10), and `Core/Key.lean`, `KeyShape` / `KeyOf` (or `KeyGaps` as in `Code/NoPanic.lean`).
- **Now:** `Statements.NoPanic` assumes `KeyOf C F τ N vk` and `inst.size < 2 ^ 31`, and concludes
  that a panic of `verify` is at `proofs/src/plonk/logup.rs:460` or
  `proofs/src/poly/kzg/mod.rs:479`.
- **Defect / counterexample:** `Code/Refute.lean` proves `not_noPanic :
  ¬ Statements.NoPanic` at `p = 7681` on the toy group. Its key `vkA` is the key of `circA`
  (`KeyOf` holds, `keyOfA`) and `EnvOk` holds; `circA`'s constraint system appends the advice
  query `(advice column 1, Rotation.cur)` while `numAdviceColumns = 1`. The proof
  `msgsWire env msgsA` makes `verify` return
  `.error (.panic "proofs/src/plonk/verifier.rs:605")`, which is neither allowed site:
  `collectQueries` indexes `advice_commitments` out of range. `KeyOf` does not carry the
  planner's checks: the advice query is of an advice column, every fixed query is of a fixed
  column, and `Midfall.Gen.permQueried vk.cs`. The other two gaps are compiled-run findings F2
  and F3 of `docs/security/J-code.md` §3.
- **Proposed:** add the planner's three conditions (`KeyGaps` of `Code/NoPanic.lean`) to
  `KeyOf` (or to `KeyShape`): every advice query reads an advice column in range, every fixed
  query reads a fixed column with a commitment, and every permutation column is queried at the
  current row (`permQueried`). Keep `Statements.NoPanic` otherwise as in C7. The keys of
  `gate_keyOf` and `full_keyOf` are proved again; `Code/Refute.lean`'s `keyOfA` becomes the
  falsifier of the new conditions; `Code/NoPanic.lean:noPanic_of_gaps` proves T10 once the two
  remaining stages (`linearize_safe`, `multiPrepare_safe`) are completed.
- **Affects:** T10, `Statements.Code`, `Core/Key.lean`; `Code/FirstHalf.lean`, `Code/NoPanic.lean`.
- **Found by:** the T10 agent reading `collectQueries` (`Exec/Verifier.lean:774`) against the
  fields of `KeyOf`, then confirming by a compiled run and the kernel (`Code/Refute.lean`);
  chapter `docs/security/J-code.md` §3.
- **Status:** proposed; waits for the owner (rule S3). Not applied. Partial progress:
  `Code/Identities.lean` (`partiallyEvaluate_safe_aux`) now proves stage 3b without `sorry`, and
  `Code/NoPanic.lean:partiallyEvaluate_safe`, `linearize_safe` and `multiPrepare_safe` (stages 4a-4c
  in `Code/MultiPrepare.lean`) are sorry-free with allowed axioms only; `noPanic_of_gaps` is
  fully proved. T10 itself still awaits the owner's decision on this proposal.


## C25. `ChainProtocol.Laws.block_inj` is false off the schedule (proposed 2026-12-29)

- **File and declaration:** `security/MidfallSecurity/Game/Protocol.lean`, structure
  `ChainProtocol` and field `ChainProtocol.Laws.block_inj` (used by `Game/Experiment.lean:ks_count`
  and by W7.G2/W7.G3 for the Reference instance `Assembly/Game.lean:refProtocol`).
- **Now:** `block_inj : ∀ j s s' m m', P.block j s m = P.block j s' m' → m = m' ∧ (j = 0 → s = s')`,
  where `P.M = List (Msg (Fr p) G₁)` for the Reference instance `refProtocol` and `P.block` is the
  verifier's absorbed block (`encodeContractProof` of the round's messages).
- **Counterexample (kernel-checked in `Assembly/Game.lean`):**
  `not_block_inj_off_schedule` proves the unconditional law false for every `EnvOk E F`,
  `s ≤ 2^256`, key `vk` and codec laws `hc`: at `j = 1`, `s = s' = #[]`,
  `m = [.g1 1]` and `m' = [.fr 0, .fr 0, .fr 0, .fr 0]` have different lengths (1 and 4) but
  `encodeContractProof E.g1 m = encodeContractProof E.g1 m'` (`encode_one_eq_four_zeros`:
  `toEip 1` is 128 zero bytes, the four scalar encodings are 4 × 32 zero bytes), so
  `block 1 #[] m = block 1 #[] m'` while `m ≠ m'`. The same shape mismatch is the one warned of
  in `SECURITY-PLAN.md` §7a.4 and `DELEGATION.md` W7.G2a ("If `block_inj` is false off the
  schedule, propose a shape predicate in `ChainProtocol` and stop").
- **Proposed:** add a slot-shape predicate to `ChainProtocol` — e.g. a field
  `slotShape : P.M → List WireSlot` (or `shape : ℕ → List WireSlot` and
  `slots : P.M → List WireSlot`) — and state `block_inj` only for messages of one shape:
  `∀ j s s' m m', P.slots m = P.slots m' → P.block j s m = P.block j s' m' → m = m' ∧ (j = 0 → s = s')`.
  For the Reference instance `refProtocol`, `P.slots m = m.map Msg.slot` and the proof is
  `Assembly/Game.lean:block_inj`, which is already proved under exactly that hypothesis; the
  T4 experiment's `infoOf`/`ks_count` then uses the law only on the schedule produced by the
  verifier (T1's `ms.map Msg.slot = schedule vk F`).
- **Affects:** T4 (`Statements.KnowledgeSound`, `KnowledgeSoundPlain`) through `ChainProtocol.Laws`
  and `refLaws` (W7.G2b/W7.G3); no headline statement in `Statements.lean` changes. `Game/Protocol.lean`'s
  `trivialProtocol` needs the new field (constant) and the empty-protocol `Laws` example is
  restated with the shape premise.
- **Found by:** W7.G2a while proving `Laws.block_inj` for `refProtocol` (`Assembly/Game.lean`:
  `encode_one_eq_four_zeros`, `not_block_inj_off_schedule`); predicted in F-assembly §3.4 and
  PLAN §7a.4.
- **Status:** proposed; waits for the owner (rule S3). Not applied: `refProtocol` currently proves
  the schedule-shaped `Assembly/Game.lean:block_inj` and leaves `refLaws` open.


## C26. T2's honest definitions and T2 at `Layers.ofLayers` are false as stated (proposed 2026-12-29)

- **File and declaration:** `security/MidfallSecurity/Completeness/Defs.lean` (`honestSets`,
  `groupedOf`, `OpeningHonest`, `IdentitiesHold`), `Completeness/Stages.lean` (`QueriesHonest`,
  `linearize_ok`, `opening_run`), and `Core/Key.lean` (`KeyOf`).
- **Defect 1 (opening order).** `honestSets` returns the raw `pointSets` of
  `constructIntermediateSets`, in first-commitment order, and `groupedOf`/`OpeningHonest` build
  `fPoly`, `qEvals`, `piPoly` from that raw order. The verifier's `buildQ` sorts the point sets by
  ascending cardinality (`sortById`). With slot A opened at `x` and `ω·x` and slot B opened at `x`
  only, raw `S.2 = [[x, ωx], [x]]` while the run uses `[[x], [x, ωx]]`, swapping the `x2` powers,
  the `x4` weights and the `qEvals` order; an honest `h` built in the raw order does not make the
  verifier accept, so `Statements.VerifierComplete` at `Layers.ofLayers` is false.
- **Defect 2 (weak `QueriesHonest`).** `QueriesHonest` does not enforce well-formed linear
  commitments (`points.size = scalars.size`, labels ≥ points): replacing the linear query's
  commitment by `.linear #[g₁, g₁] #[linPoly.eval τ] #[]` keeps `QueriesHonest` (its `comValue`
  is still `commit τ linPoly`) but `buildQ` panics in `asTerms` (`points.size = 2 ≠ 1 =
  scalars.size`, `query.rs:154`), so `openRun` fails.
- **Defect 3 (`linearize_ok` / `KeyOf`).** Take a circuit with `numFixedColumns = 1`,
  `fixedQueries` containing column `5`, no gates/lookups and `vk.fixedCommitments.size = 1`. Every
  field of `KeyOf` holds, but `collectQueries` hits `atIndex vk.fixedCommitments 5`
  (`verifier.rs:640`) and `linearizeAt` errors. This is the same planner-condition gap as F3 of
  J-code (§3) and C24 (fixed/advice/perm query bounds).
- **Proposed:** replace `honestSets`/`OpeningHonest` by the `Formulas.setsOf`/sorted `buildQ`
  order; strengthen `QueriesHonest` with `QueryCommitmentWF` (`∀ q ∈ qs, points.size =
  scalars.size` and labels cover points); add the planner's fixed-query/advice-phase bounds to
  `KeyOf` (the fixed-query part of C24); state `opening_stage_corrected` as in
  `Completeness/Stages.lean` (with explicit phase runs, `DescribesRun`, and `hu`).
  `honestMsgs_schedule`, `firstHalf_ok` are proved and unaffected; `linearize_ok` and
  `opening_run` are the two statements to replace.
- **Affects:** T2 `Statements.VerifierComplete` at `Layers.ofLayers`, `HonestAccepted`,
  `verifierComplete'`; `Completeness/Defs.lean`, `Completeness/Stages.lean`, `Core/Key.lean`.
- **Found by:** the T2 agent during W7.T2 while proving the four stages; counterexamples as
  above (kernel-checked computations where finite).
- **Status:** proposed; waits for the owner (rule S3). Not applied. `honestMsgs_schedule` and
  `firstHalf_ok` are proved in `Completeness/Stages.lean`. Earlier `assert` leaves unchanged.
- **Partial progress (2026-12-29):** `Completeness/C26.lean` adds `parse_honestMsgs`, which
  identifies `Abs.parse vk F (honestMsgs h τ)` with the honest commitments, limb tail, evaluations,
  `fCom`, `qEvals` and `pi` under the read-length hypotheses (no `sorry`, allowed axioms).


## C27. `identities_values` and `identities_abs` omit `DeltaOf E C` (proposed 2026-12-29)

- **File and declaration:** `security/MidfallSecurity/Assembly/Identities.lean`,
  `identities_values` and `identities_abs`.
- **Now:** both take `hids : Formulas.identitiesOf E.delta vk F inst ch pr.evals = some ...`,
  whose permutation values use `E.delta`, while both conclude equality with `identityEntries` built
  from `permIdentitiesC env C ... ch`, whose `Permutation.permIdentities` uses `C.δ`
  (`Permutation.permIdentities C.ω C.δ ...`). Neither statement assumes `DeltaOf E C` (defined in
  `Core/Key.lean`: `E.delta = C.δ`), and nothing else in their hypotheses relates `E.delta` to
  `C.δ` (`KeyOf` constrains `C`, not `E`; `FormsEnv` has no delta field).
- **Defect:** the statements are missing the link between `E.delta` and `C.δ`. The permutation
  identity terms depend on `δ` (the products `v + β·x·δ^(cL+i) + γ`), so changing `E.delta` while
  keeping `C`, `vk`, `ch`, `pr` and `hids` (with the corresponding `V.ids`) changes the left side
  without changing the right side. The T3 assembly already carries `DeltaOf E C` as a separate
  hypothesis; the internal lemma just forgot to take it.
- **Proposed:** add `DeltaOf E C` to `identities_values` and `identities_abs` (no other change).
  I have added and proved, without changing the frozen declarations, the corresponding declarations
  `identities_values_of_delta` and `identities_abs_of_delta` in
  `Assembly/Identities.lean`, with the same arguments plus `(hD : DeltaOf E C)`, so the assembly can
  use them immediately. If the owner accepts the change, either rename these into the frozen names
  and re-record the baseline, or keep the new names and remove the two superseded statements.
  `identities_values` remains the one `sorry` in `Assembly/Identities.lean`; all its helper
  lemmas, `identities_values_of_delta`, `identities_abs_of_delta`, and all other declarations in the
  file are proved.
- **Affects:** W7.S5/W7.S6 assembly only; no headline statement changes.
- **Status:** proposed; waits for the owner (rule S3). Not applied to the frozen names.


## C28. T3/T3′/T7 need the proof messages' schedule hypothesis (proposed 2026-12-29)

- **File and declarations:** `security/MidfallSecurity/Statements.lean`, `Statements.SoundCore`
  (T3), `Statements.SoundCoreReference` (T3′), `Statements.ContractSoundCore` (T7); and the
  link `Assembly/Layers.lean:contractSoundCore_of_soundCore`.
- **Now:** `SoundCore` and `SoundCoreReference` quantify `ms : List (Msg …)` and assume
  `verifyVia … (msgsWire E ms) = .ok ()` (or `verify … (msgsWire E ms) = .ok ()`).  They do not
  assume `ms.map Msg.slot = schedule vk F`.  `ContractSoundCore` existentially produces `ms` with
  the same acceptance hypothesis.
- **Defect:** `verifyVia` sees `ms` only through `msgsWire E ms`.  `msgsWire` is injective only
  among lists with the same slot pattern (`Code/Canonical.lean:msgsWire_inj`), because a 48-byte
  point and 32-byte scalar have different widths but totals can coincide (96 bytes is two points
  or three scalars; see the counterexample discussion in `Code/Canonical.lean`).  The rest of T3
  reads `ms` itself: `Abs.parse`, `extract`, `Reps.poly`, `Abs.challenges` and `Outcome`.  Zero-safe
  refinement S1 (`Abstract/RefinementZeroSafe.lean:verifyVia_zeroSafe_refines_abs`) therefore
  needs `ms.map Msg.slot = schedule vk F`; without it the acceptance hypothesis does not tie the
  proof bytes to the parsed messages used in the conclusion.  For T7 the schedule is available
  from `readMsgsVia_scheduled` (`Proofs/Algebra/Schedule/Facts.lean`), but
  `contractSoundCore_of_soundCore` currently discards it (`obtain ⟨-, hw⟩`).
- **Proposed:** add `(hms : ms.map Msg.slot = schedule vk F)` to the hypotheses of `SoundCore`
  and `SoundCoreReference`; add the conjunct `ms.map Msg.slot = schedule vk F` to the existential
  conclusion of `ContractSoundCore`; in `contractSoundCore_of_soundCore` keep both components of
  `readMsgsVia_scheduled` and pass the schedule to `h3`.  No other headline changes.
- **Affects:** W7.S6 (T3/T7); S1 already has the hypothesis in the refined theorem.
- **Status:** proposed; waits for the owner (rule S3).  Not applied.

## C29. T3/T2 assembly needs the fixed-commitment array size from `KeyOf` (proposed 2026-12-29)

- **File and declarations:** `security/MidfallSecurity/Core/Key.lean` (`KeyOf` / `KeyShape`);
  consumers in `Assembly/Explained.lean`, `Assembly/Identities.lean`, `Assembly/OpeningExplain.lean`,
  `Assembly/AbsSound.lean`.
- **Now:** the opening-claim and identity-value assembly takes
  `hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns` as an explicit hypothesis
  (`explained_of_reps`, `slotPolyOf_spec`, `identities_values_of_delta`, `identities_abs_of_delta`,
  `explainedAbs_opening`, `polyAtSlot_spec`, `linPolyOf_commit`, `satisfied_of_abs`). `KeyOf.fixed`
  says `∀ c < C.cs.numFixedColumns, vk.fixedCommitments[c]? = some (commit (C.fixedPoly c))`,
  which implies `C.cs.numFixedColumns ≤ vk.fixedCommitments.size` and bounds no entry past
  `numFixedColumns`; `KeyShape.trace.counts` only counts opened non-simple fixed queries.
- **Defect:** a key whose `fixedCommitments` array has extra entries past `C.cs.numFixedColumns`
  satisfies all fields of `KeyOf` but not `hfixSize`; a fixed query at such a column can have a
  slot commitment while `KeyOf.fixed` gives no polynomial for it. So T3/T3′/T7 (and the T2
  assembly) cannot derive `hfixSize` from `KeyOf` as stated; they would need it as an extra
  hypothesis, or `KeyOf` must constrain the array size.
- **Proposed:** add `vk.fixedCommitments.size = C.cs.numFixedColumns` (equivalently, the
  `≤` direction together with `KeyOf.fixed`; generated keys satisfy it) to `KeyOf` (or
  `KeyShape`). If preferred, add `hfixSize` to the hypotheses of the affected statements.
- **Found by:** assembling W7.S6 with `OpeningExplain.explainedAbs_opening` and
  `OpeningExplain.polyAtSlot_spec`; `KeyOf.fixed` proves only the opposite bound.
- **Status:** proposed; waits for the owner (rule S3). Not applied.

## C30. `residualBound` does not bound the lookup/identity degree when `outerSingleHCommitment` is on (proposed 2026-12-29)

- **File and declarations:** `security/MidfallSecurity/Assembly/Bad.lean` (`residualBound`, `xBad`);
  the residual guard used by `Assembly/IdentityDegrees.lean` (`xGuard_of_keyOf`) and
  `Assembly/AbsSound.lean` (`satisfied_of_abs` / `outcome_of_mem_badX`).
- **Now:** `residualBound C F N` contains the factor `(quotientLimbsC C F + 1)`, but no factor
  bounding `circDeg C` (or `C.cs.minimumDegree`). `IdentityDegrees.flatIdentities_natDegree_le_residualBound`
  needs `hdeg : circDeg C ≤ (maxExprDegC C + 2) * (quotientLimbsC C F + 1)`; when
  `F.outerSingleHCommitment = false` this follows because `quotientLimbsC C F = circDeg C - 1`
  (and is exposed as `xGuard_of_keyOf_of_outerSingle_false`), but when
  `F.outerSingleHCommitment = true`, `quotientLimbsC C F = 1`, so the RHS is twice
  `maxExprDegC C + 2` and no longer bounds `circDeg C`.
- **Defect:** `KeyOf` does not bound `circDeg C` by `maxExprDegC C`; lookup chunk width and the
  identity-polynomial degrees can grow with `circDeg C` while `maxExprDegC C`, `idBound C` and `N`
  stay small. Then the `xBad` residual can have degree above `residualBound`, so `xBad` (guarded) is
  empty while the unguarded `badX` set can be non-empty: T3's `badX` exclusion cannot be derived
  from `¬BadChallenge` for profiles with `outerSingleHCommitment = true`.
- **Proposed:** either include a `circDeg` factor in `residualBound` (e.g. multiply by
  `(circDeg C + 1)`) or add `hdeg` (or a bound `C.cs.minimumDegree`/`circDeg C ≤ …`) to `KeyOf`
  or the T3/T3′/T7 hypotheses. The deployed Solidity profile has `outerSingleHCommitment = false`,
  where the existing `residualBound` suffices.
- **Found by:** `IdentityDegrees` proving `xGuard_of_keyOf`; stated and documented there.
- **Status:** proposed; waits for the owner (rule S3). Not applied.

## C31. `thetaBad` is guarded by `WidthUniform`, which `KeyOf` does not carry (proposed 2026-12-29)

- **File and declarations:** `security/MidfallSecurity/Assembly/Bad.lean` (`thetaBad`, `lookupRows`);
  `Assembly/LookupBridge.lean` (`thetaBad_subset_badTheta_chunked`,
  `badTheta_chunked_subset_thetaBad`); `Assembly/AbsSound.lean` (`satisfied_of_abs` needs
  exclusion from the unguarded union of chunked `badTheta` sets).
- **Now:** `Bad.thetaBad env C` is `⋃ l, if WidthUniform C.usable L.tableExpressions.size R then
  badTheta C.usable R else ∅`, where `R = lookupRows env L`. The `WidthUniform` guard compares every
  lookup input tuple's width (`L.inputExpressions[j].size`) with `L.tableExpressions.size`.
  `KeyOf` (`Core/Key.lean`) has no field requiring lookup input tuples and table tuples to have the
  same width; `KeyShape.trace.chunks` only checks that each lookup chunking succeeds.
- **Defect:** for a key whose lookup inputs have a different width from its table expressions,
  `WidthUniform` is false, so `thetaBad` is empty and no `θ` is a `BadChallenge`; however the chunked
  LogUp layer can still have `θ ∈ ⋃ l, badTheta C.usable (lookupRows ... (cl l))` (the
  compressed relation can hold while the raw tuple lists have different lengths). Then the T3
  proof cannot derive either `Circuit.Satisfied` or `BadChallenge` from acceptance.
- **Proposed:** add lookup width uniformity to `KeyOf`/`KeyShape` (for every lookup, every
  `L.inputExpressions[j]` has size `L.tableExpressions.size`), or require it in the T3/T3′/T7
  hypotheses. Generated keys satisfy it (LogUp tuples have the table width).
- **Found by:** assembling W7.S6; `LookupBridge` proves the two inclusions and exposes the width
  premise of the reverse one.
- **Status:** proposed; waits for the owner (rule S3). Not applied.

## C32. T3 assembly needs equal-commitment polynomial consistency and linearisation uniqueness (resolved without statement change, 2026-12-29)

- **File and declarations:** `security/MidfallSecurity/Statements.lean` (`SoundCore`,
  `SoundCoreReference`, `ContractSoundCore`); consumers in `Assembly/OpeningForms.lean`
  (`formsEnv_of_absClaimsTrue`), `Assembly/ClaimsLin.lean`
  (`claimsTrue_linEval_of_no_earlier`, `claimsTrue_linEval_of_polyEq`) and
  `Assembly/SoundCore.lean` (`soundCore_of_pieces`).
- **Now:** `Groups.ofAbs` / `openingGrouped` choose one query polynomial per commitment
  **value** (`claimPoly` picks the first claim with that value). Two facts are therefore needed
  in the `ClaimsTrue` branch of T3:
  1. `hCongr`: if two claims in `V.queries` have the same commitment value, their query
     polynomials (`queryPoly C F vk ch ρ.poly V.ids.toList k`) agree. Without this, the
     `ClaimsTrue → FormsEnv` adapter cannot read the evaluation arrays from the grouped claims.
  2. `huniq`: no claim before the last (linearisation) claim has commitment `V.linCom`; without
     it `claimPoly V.queries qpoly V.linCom` may pick an earlier slot's polynomial, and
     `ClaimsTrue` only gives that polynomial at `x`, not `linPolyOf` at `x`; so
     `hlinEval : (linPolyOf C F vk ch ρ.poly V.ids.toList).eval ch.x = V.linEval` needed by
     `satisfied_of_abs` does not follow. (Equivalently one may assume
     `claimPoly V.queries qpoly V.linCom = linPolyOf ...`, or equality of evaluations at `x`.)
- **Evidence:** `ClaimsLin.obstruction_7681` exhibits over `ZMod 7681` distinct polynomials
  `X` and `0` with equal evaluation (hence equal commitment) at `τ = 0` and different values at
  `x = 1`, showing that neither uniqueness nor `hCongr` follows from a commitment's equality
  under `τ`. `ClaimsLin.claimsTrue_linEval_of_no_earlier` and
  `claimsTrue_linEval_of_polyEq` prove the needed evaluation from the stated uniqueness
  conditions.
- **Proposed:** include these consistency hypotheses in T3/T3′/T7 (or strengthen the algebraic
  model `Reps`/`Abs.AcceptsZS` so that equal commitments across slots carry equal polynomials and
  the linearisation slot is the only source of `V.linCom`, e.g. add them to `Layers.AbsAccepts`
  / `Abs.AcceptsZS` as rows, or to the hypotheses of `SoundCore`). They are true for honest runs;
  the question is which object the owner wants to carry them.
- **Status:** resolved in the assembly without changing any frozen statement. A collision
  (`ClaimInconsistent`: two equal commitments with unequal assigned query polynomials) is routed
  to the existing `Outcome` root branch via `outcome_of_claimCollision` and `queryPoly_spec`; on
  the non-collision branch `claimPoly_linCom_of_congr` yields the linearisation polynomial and
  `claimsTrue_linEval_of_polyEq` supplies its evaluation. Therefore `hCongr` and `huniq` are no
  longer parameters of `Assembly.SoundCore.soundCore_of_pieces`. The counterexample
  `ClaimsLin.obstruction_7681` remains valid as an explanation of why the old direct route needed
  them, but no T3 hypothesis change is needed. The conditional assembly is
  `Assembly.SoundCore.soundCore_of_pieces`, with C28-C31 as explicit parameters.

## C33. `ChainProtocol.Laws.errDeg` must be restricted to valid explanations (proposed 2026-12-29)

- **File and declaration:** `security/MidfallSecurity/Game/Protocol.lean`,
  `ChainProtocol.Laws.errDeg` (used by `Game/Experiment.lean:win_cover`).
- **Now:** `errDeg : ∀ s ms es ch, (P.errPoly s ms es ch).natDegree ≤ D`.
- **Defect:** `es` is an arbitrary coefficient list, not assumed valid (`P.Valid τ ms es`). For the
  Reference protocol `refProtocol`, `errPoly` is layer E's opening error polynomial on
  `polyEnv es`; arbitrary coefficient lists may contain polynomials of any degree, so no fixed
  `D : ℕ` can bound its degree for all `es`. T4 only uses `errDeg` on a winning outcome, where
  `P.Valid τ ms es` holds (`win_cover` already has `hV`).
- **Proposed:** add the validity premise:
  `errDeg : ∀ τ s ms es ch, P.Valid τ ms es → (P.errPoly s ms es ch).natDegree ≤ D`.
  No headline statement changes; `win_cover` passes the existing `hV`. The corrected law for the
  Reference protocol is proved without changing the frozen field:
  `Assembly/GameLaws.refProtocol_errDeg` (degree `≤ N` at the concrete `soundPending` record,
  from `Valid` via `repsOfValidCoeffs` and `openingErrPoly_natDegree_le`).
- **Found by:** salvage review of the T4 worktree (`kimi-c25-t4`); also needed together with C25
  for `refLaws`.
- **Status:** proposed; waits for the owner (rule S3). Not applied to the frozen declaration.

## Applied forms of C24–C33 (approved by the owner 2026-12-30)

- **C24.** `Core/Key.lean` `KeyOf` gained `adviceQueriesBound`, `fixedQueriesBound` and
  `permQueried` (the three `KeyGaps` checks).  Witnesses in `Witness/CoreToy.lean`,
  `Witness/FullCore.lean` and `Code/Refute.lean` updated; `Code/Refute.lean`'s old `keyOfA` /
  `not_noPanic` counterexample removed.  **T10 proved** as `Assembly/Headline.lean:t10_headline`
  (`#print axioms` = `propext`, `Classical.choice`, `Quot.sound`).
- **C25.** `Game/Protocol.lean` `ChainProtocol` gained `Shape`, `slots`, `shape`;
  `Laws.block_inj` now takes `P.slots m = P.slots m'`, and `Laws` gained `accepts_shape`.
  `ChainProtocol.Laws.errDeg` also carries C33's validity premise.  `Assembly/Game.lean`
  `refProtocol` and `block_inj`/`init_*` are parameterized by `shape`; `Experiment.lean`
  `infoOf`/`chain_info`/`badHit_of_bad`/`win_cover` updated.
- **C26.** `Completeness/Defs.lean` `honestSets` sorts point sets by `buildQ`'s `sortById` order
  (same grouping as `Formulas.setsOf`); `groupedOf` reads the sorted list.
  `Completeness/Stages.lean` `QueriesHonest` includes `QueryCommitmentWF`.  `honestMsgs_schedule`
  re-proved.  The two false stages (`linearize_ok`, `opening_run`) are still the remaining
  `sorry`s in `Completeness/Stages.lean` (lines 534, 573) and T2 remains to be proved.
- **C27.** `Assembly/Identities.lean`: `identities_values` and `identities_abs` now take
  `DeltaOf E C`; old `_of_delta` declarations renamed into the frozen names and the old false
  `sorry` declarations removed; `AbsSound.satisfied_of_abs` updated.
- **C28.** `Statements.lean` `SoundCore`, `SoundCoreReference` gained
  `ms.map Msg.slot = schedule vk F`; `ContractSoundCore` gained the schedule conjunct;
  `Assembly/Layers.lean` links pass it.  **T3/T3′/T7 proved** as `t3_headline`,
  `t3prime_headline`, `t7_headline` (allowed axioms only).
- **C29.** `KeyOf.fixedSize : vk.fixedCommitments.size = C.cs.numFixedColumns`.
- **C30.** `KeyOf.degreeBound` (key-local copies `keyCircDeg`, `keyMaxExprDeg`,
  `keyQuotientLimbs` equal to `Assembly.Bad`'s `circDeg`, `maxExprDegC`, `quotientLimbsC`);
  `Assembly/Bad.lean` proves the three equalities.  `soundCore_of_pieces` derives `hdegX`.
- **C31.** `KeyOf.lookupWidth`; `soundCore_of_pieces` derives the `WidthUniform` premise via
  `widthUniform_lookupRows`.
- **C32.** Resolved earlier without statement change.
- **C33.** `Laws.errDeg : ∀ τ s ms es ch, P.Valid τ ms es → …`; `Experiment.win_cover` passes
  `hV`; `Assembly/GameLaws.refProtocol_errDeg` proves the corrected law.

## C34. T4's `ChainProtocol.accepts` must depend on the setup secret/key family (proposed 2026-12-30)

- **File and declarations:** `Game/Protocol.lean` (`ChainProtocol.accepts`, `Laws.core`,
  `Laws.pairing`, `Laws.accepts_shape`), `Game/Experiment.lean` (`Win`, `candidate`, `reduce`,
  `win_cover`, `ks_count`, `badHit_of_bad`, `ks_bound`), and the Reference instance in
  `Assembly/Game.lean`/`Assembly/GameLaws.lean`.
- **Now:** `ChainProtocol.accepts : S → List M → List F → Prop` has no setup secret `τ`, key
  `vk`, or verifier parameters. T4 (`Statements.KnowledgeSound`) quantifies over a key family
  `vkOf : Fr p → VerifyingKey` and has no fixed `SrsOf τ params`; actual Reference acceptance is
  `verify E H F params (vkOf τ) inst π`, which depends on `τ` through the key commitments and
  the KZG verifier parameters (`SrsOf τ params`). Therefore `Laws.pairing` (which quantifies `τ`)
  cannot be proved for the Reference instance with a single fixed `accepts`, and `ks_bound`
  cannot instantiate the Reference game across the key family.
- **Proposed:** make the acceptance predicate setup-parametrized:
  `accepts : F → S → List M → List F → Prop`; `Laws.core` and `Laws.accepts_shape` take the
  setup secret `τ` and use `P.accepts τ`; `Laws.pairing` uses `P.accepts τ`; `Win`, `candidate`
  and the counting theorems pass the same `τ` to `P.accepts`. The headline
  `Statements.KnowledgeSound`/`KnowledgeSoundPlain` and `Layers` field types stay unchanged;
  `L.ksExperiment`/`L.rootAdvantage` are defined from this τ-parametrized game in the
  `Pending` record for the Reference.
- **Why it is honest:** the setup secret is part of the game's sampling (`mkSetup : F → Setup`);
  the adversary is algebraic under each `τ`; all bad sets, `errPoly`, `valid`, `diff`, and the
  extractor remain independent of `τ` for the Reference instance, and only acceptance/pairing
  read `τ` (as they must, since commitments and `SrsOf` depend on `τ`).
- **Affects:** T4, T4′ (`Statements.KnowledgeSound`, `KnowledgeSoundPlain` text unchanged), T7
  only through its use of T3 (not affected), and W7.G2b/W7.G3. No other headline statement
  changes.
- **Status:** approved by the owner 2026-12-30; applied in commit `4d3c3d8a` (T4/T4′ at `gamePending`).

## C35. `QueriesHonest` needs the query commitment slots (proposed 2026-12-30)

- **File and declaration:** `security/MidfallSecurity/Completeness/Stages.lean`, `QueriesHonest`.
- **Defect:** after the applied C26 changes (`QueryCommitmentWF` and sorted `honestSets`),
  `QueriesHonest` still constrains only query points, commitment values and evaluations, not
  the commitment slots. Arbitrary slot renamings preserve `QueriesHonest` while changing the
  verifier's grouping, so `opening_run`'s conclusion for `groupedOf … (honestSets … x)` is false
  as stated.
- **Proposed:** add the conjunct
  `qs.toList.map (fun q => slotOf q.commitment) = (queryShape vk F).map (fun s => s.1)`
  to `QueriesHonest`. `linearize_ok` already produces this equality (`T2Rows.linearizeAt_ok_of_rows`),
  and together with `QueryCommitmentWF` it implies the slot comparison, value-by-slot and label
  facts used by the opening stage, without replacing `opening_run`.
- **Affects:** T2 only (`Completeness/Stages.lean`, `verifierComplete'`); headline statements
  unchanged.
- **Status:** approved by the owner 2026-12-30; applied in commit `cfb7d05a` (`QueriesHonest`
  strengthened, `linearize_ok` re-proved).

