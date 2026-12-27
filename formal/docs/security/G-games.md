# G. Games: T4, knowledge soundness

Status (2026-12-27, wave 2): `ks_count`, `card_badHit_le`, `card_coll_le` and `ks_bound` are
proved in `Game/Experiment.lean`, which has no `sorry`. They rest on nine small lemmas stated in
`Game/TableCount.lean` (table counting) and `Game/Bytes.lean` (byte facts), handed to a helper
agent; until those are filled the four theorems print `sorryAx`. One definition changed, with
approval: `MismatchAt` gained the conjunct `t.1 < P.k` (proposal C11, §9). Files:
`formal/security/MidfallSecurity/Game/{Chain,Protocol,TableCount,Bytes,Experiment}.lean`, all
compiling with `cd formal/security && lake build MidfallSecurity.Game.Experiment`. Lean imports
Mathlib and `Midfall.Reference.Common.Codec` only: no VCVio, no ArkLib, no Core file other than
`Core/Count`.

## 1. What the verifier computes

The transcript is a hash chain (`Exec/Transcript.lean:150-169`; Rust `transcript/implementors.rs:187-213`):
`q_0 = A_0`, `q_(i+1) = wordToBytesBE (H q_i) ++ A_(i+1)`, challenge `i` = `frOfDigest (H q_i)`
(`Common/Codec.lean:61`). `Game/Chain.lean` is that closed form. Linking it to `Reference.verify`
(`challenge_eq`, the absorbed blocks of each round) is layer A's job and is not done here.

## 2. The predicate at stake

An algebraic adversary with at most `Q` hash queries outputs a statement, messages and
explanations. It **wins** when the abstract verifier accepts and the extracted witness fails the
relation. T4 bounds the number of (secret, oracle table) pairs on which it wins.

**What changed from SPEC §7.4, and why.**
1. **Counting form, not VCVio.** The coordinator asked for a crude skeleton fast. So the oracle is
   lazy: the `t`-th fresh query gets `a t`, and `a : Fin (Q+k) → H256` ranges over a finite set.
   A probability is a count divided by `|F| · 2^(256(Q+k))`. The VCVio form is a later task (§5).
2. **Explanations go with each hash query.** The adversary attaches an explanation for every
   round's reading of the bytes (`ℕ → X`, the round's fixed-width layout). If it explained only its
   final output, it could pick the polynomials after seeing the challenges. Then no bad set would be
   fixed before its challenge, and a straight-line proof would fail.
3. **The theorem is generic.** It is stated for a record `ChainProtocol` with `Laws`. The Reference
   instance (layers A to F supply each law) is **open**: the Core types it needs (`Circuit`,
   `KeyOf`, `Reps`, `extract`, `Abs.challenges`) did not exist when this was written.
4. **Adversaries are deterministic query trees** (`Strat`). A randomised adversary is an average
   of deterministic ones, and the bound passes to it by averaging (this step is not stated in Lean).
5. **A mismatch is only counted on a round the verifier hashes** (C11, 2026-12-27). `MismatchAt`
   requires `t.1 < P.k`. Without it the frozen `ks_count` was unprovable; §9 gives the
   counterexample.

## 3. Statements (copied from the compiled files)

Proved, with no `sorry` (axioms `propext`, `Quot.sound`):

```lean
theorem length_chainFrom (H : Bytes → H256) (pre : Bytes) (blocks : List Bytes) :
    (chainFrom H pre blocks).length = blocks.length                                -- [proved]
theorem chainFrom_congr (H H' : Bytes → H256) (pre : Bytes) (blocks : List Bytes)
    (h : ∀ q ∈ chainFrom H pre blocks, H q = H' q) :
    chainFrom H pre blocks = chainFrom H' pre blocks                              -- [proved]
```

The record's laws (`Protocol.lean`, [compiled]; the empty protocol satisfies them, by an `example`
[proved]): `block_inj`, `init_size`, `init_prefix`, `core` (T3 for the record), `pairing` (layer E),
`errDeg`, `diff_root` (two valid explanations that differ give a root), and `bad_count`.

```lean
theorem ks_count {d : ℕ → ℕ} {D Q : ℕ} (hL : P.Laws d D) {Setup : Type} (mkSetup : F → Setup)
    (A : Setup → Strat (Bytes × (ℕ → P.X)) (P.S × List P.M × List P.X))
    (hA : Algebraic P toF mkSetup A (Q + P.k)) (hQ : ∀ x, (A x).Bounded Q) :
    #{ω | Win (outcome …)} ≤ #{ω | BadHit …} + #{ω | Coll ω.2 …}
                             + #{ω | rootWins mkSetup D (reduce P toF A) ω.1 ω.2}   -- [proved]
theorem card_badHit_le … (hb : ∀ j s ms es ch, AtMost (P.bad j s ms es ch) dmax)
    (hf : ∀ c : F, AtMost {h : H256 | toF h = c} mult) (hQ : ∀ x, (A x).Bounded Q) :
    #{BadHit} ≤ Fintype.card F * ((Q + P.k) * (dmax * mult) * 2 ^ (256 * (Q + P.k - 1)))  -- [proved]
theorem card_coll_le … (hinit : P.init.size = 32) … :
    #{Coll} ≤ Fintype.card F * ((Q + P.k) * (Q + P.k) * 2 ^ (256 * (Q + P.k - 1)))  -- [proved]
theorem ks_bound … :
    #{Win} ≤ |F|·(Q+k)·dmax·mult·2^(256(Q+k-1)) + |F|·(Q+k)²·2^(256(Q+k-1)) + #{rootWins (reduce A)}
                                                    -- [proved from the three lemmas above]

([proved] means: no `sorry` in `Game/Experiment.lean`; the proofs use the nine lemmas of
`Game/TableCount.lean` and `Game/Bytes.lean`, which are stated and assigned to a helper.)
```

(`#{…}` abbreviates `(Finset.univ.filter …).card` over `F × (Fin (Q + P.k) → H256)`; see the file
for the full text.) Divided by `|F| · 2^(256(Q+k))`, `ks_bound` is T4:

    Pr[win] ≤ (Q+k)·dmax·mult / 2^256 + (Q+k)² / 2^256 + Pr[root game won by reduce A].

Here `mult = digestMult p = 3` for BLS12-381, `dmax` is the largest count of SPEC §6.3, and the
chain constant is `c = 1`.

## 4. Proofs in prose

- **`ks_count`** (pointwise, error 0). On a win, `core` gives one of three cases. (a) `errPoly ≠ 0`:
  `pairing` makes `τ` a root, and `candidate` returns `errPoly`. (b) A bad challenge `j`: the
  verifier's query `j` was first answered fresh at some index. Outside `Coll`, `infoOf` rebuilds
  round `j` with the final prefix (induction on `j`, using `block_inj` and `init_prefix`), so that
  index is in `hits`. The one exception is a query-time explanation that differs from the final
  one: `candidate` then returns a `diff`, which is a root by `diff_root`.
- **`card_badHit_le`** (error `T·dmax·mult/2^256`, `T = Q+k`). Take a union over the fresh index
  `t`. The bad set at `t` depends only on `a 0 … a (t-1)`, and `a t` must lie in its preimage
  under `toF`, which has at most `dmax·mult` elements (`AtMost.preimage`).
- **`card_coll_le`** (error `T²/2^256`). Each of the three events fixes one coordinate of `a` from
  earlier ones: `T(T-1)/2` pairs for collisions, `T` for `init`, `T(T-1)/2` for order.
- **`ks_bound`**: `ks_count`, then `gcongr` with the two counts. Proved.

## 5. What the Lean proves, and what is missing

Done (wave 2): the three lemmas, by the cut of §8. `card_coll_le` uses neither of its hypotheses
`hinit` and `hQ`: the digest encoding is injective whatever `init` is, and an earlier fresh query is
fixed before a later answer whatever the number of queries. Both stay in the frozen statement.

Missing:
- the nine lemmas of `Game/TableCount.lean` and `Game/Bytes.lean` (assigned to a helper);
- the Reference instance of `ChainProtocol` and its `Laws` (from A to F);
- the VCVio restatement (`OracleSpec.randomOracle`, `IsTotalQueryBound`, and
  `prEvent_randomOracle_le_of_bad_queries` for the bad hits);
- T4′ (`numChallenges = 0`, where `rel` does not read `ch`) and the bound evaluated for the
  deployed key;
- the vacuity examples (an adversary that knows `τ` wins through `rootWins`; an honest run wins
  nothing, layer I).

## 6. Hypotheses and why

- `hL.core`: without it nothing links acceptance to the relation; the empty `bad` sets would make
  the theorem false.
- `hL.pairing`: without it a non-zero `errPoly` need not vanish at `τ`, and the reduction would lose.
- `hL.diff_root`: without it the adversary could re-explain a commitment after seeing its challenge.
- `hA` (algebraic): without explanations there is nothing to extract from.
- `hQ`: without a query bound the adversary can query until it finds a bad challenge.
- `block_inj`, `init_prefix`: without them one query could sit in two rounds of the chain.

## 7. Vacuity

`Laws` is satisfiable (the `example`). The conclusion is not trivial: `rootWins` needs a non-zero
polynomial of degree at most `D` with root `τ`. The counts are tight up to constants: an adversary
that queries `Q` random first-round messages hits a bad `θ` with probability about
`Q·dmax·mult/2^256`. No joint witness on the Reference is given (the instance is open).

## 8. The cut of the three lemmas (wave 2)

All helpers are in `Game/Experiment.lean` between `rootWins` and `ks_count` (they need its
definitions), except the generic ones in `Game/TableCount.lean` and `Game/Bytes.lean`.

**One run.** `Strat.bind`, `chainStrat`, `fullStrat` make the whole of `outcome` one `runStrat`
(`runStrat_bind`, `chainLazy_eq_runStrat`, `outcome_st`); `Strat.Bounded.{mono,bind}`,
`chainStrat_bounded`, `fullStrat_bounded`, `fresh_runStrat_le`: at most `Q + k` fresh answers.
`AskStep`, `runStrat_reach`, `ask_of_lookup_{some,none}`, `ask_extends`, `ask_grow`, `Tidy`,
`reach_extends`, `reach_grow`: a run is a sequence of oracle calls, and every list of the
bookkeeping only grows at the end.

**Prefix determinism** (`run_split`), the key lemma: either a run never draws answer `n`, and then
it is the same for every table that agrees below `n`; or it reaches a state `st₀` with `n` answers
drawn and a fresh query pending, the same for every such table.

**`card_badHit_le`.** `hit_fibre_le`: by `run_split` at `t`, with every other answer fixed, the
hit at `t` is decided by the bad set fixed in `st₀`, so at most `dmax · mult` values of answer `t`
make it (`AtMost.preimage`). `hits_lt`: hits are below `Q + k`. Then `card_table_fibre_le`
(one pinned coordinate costs `2^256`), the union over `t` (`card_exists_fin_le`) and over the
secret (`card_pair_le`).

**`card_coll_le`.** `CollAt` charges a collision to its larger index (`exists_collAt_of_coll`);
`freshQ_take_update`: the first `j` fresh queries do not move with answer `j`; `collAt_fibre_le`:
at most `2j + 1` values of answer `j` (`j` earlier answers, one preimage of `init`, one value per
earlier query); `Σ_{j<T} (2j + 1) = T²` (`sum_fin_two_mul_add_one`).

**`ks_count`.** `Inv` (every cached answer is a drawn `a t` with query `freshQ[t]`; every logged
query is cached; table keys are drawn answers in order), `inv_reach`. `chain_struct`, `win_chain`:
the verifier's `k` log entries, their answers `vAns` and challenges. `DecompAt`,
`decomp_of_run`, `decomp_facts`: a run cut at a fresh index fixes `freshQ[n]`, the first logged
explanation, the hit and the table entry. `cache_inj`, `ext_inj`, `vq_distinct`: off `Coll`, the
verifier's queries are distinct. `mismatch_valid`: off `Coll`, every `MismatchAt` witness is a
valid adversary explanation (this is where C11 is needed). `chain_info`, by induction on the
round: off `Coll` and without a mismatch, `infoOf` rebuilt round `j` with the final prefix.
`badHit_of_bad`: a bad challenge is then a hit. `win_cover`: the pointwise inclusion, by
`Laws.core`; `ks_count`: the union bound.

## 9. C11: `ks_count` was unprovable as first stated

**Found by** the truth check made before proving (wave 2, layer G): reading which
`MismatchAt` witnesses `candidate`'s `Classical.choose` may pick, and asking whether each is a
root.

`vQuery o j` reads the verifier's log with default `ByteArray.empty`, so at `j = k` (the final
message, never hashed) it is the empty string. An adversary that hashes the empty string with an
explanation `qx`, `qx k ≠ es[k]`, makes `MismatchAt o (k, ms[k], es[k], qx)` true, and `QValid` says
nothing about the empty string (no round reads it), so `qx k` need not be valid and
`diff ms[k] (qx k) es[k]` need not be a root. When a genuine mismatch (round `< k`) is also present,
`candidate` takes `h.choose` over both, and whether the reduction wins depends on
`Classical.choice`. Instance: `F = ZMod 2`, `k = 1`, `X = Fin 3`, `valid e := e < 2`,
`bad := univ` when `es.take 1 = [0]`, else `∅`; `errPoly := 0` when `es[0] = 0`, else `X² − X`;
`diff := X² − X` on valid distinct pairs, else `0`; the adversary hashes `block 0` with
explanation `1`, then the empty string with explanation `2`, and outputs `es = [0, 0]`. Every
`(τ, a)` is a win, none is a bad hit, collisions are rare, and `rootWins` holds only where
`choose` picks round `0`. **Fix (approved, statement-changes C11, plan S21):** `MismatchAt`
requires `t.1 < P.k`; then off `Coll` every witness is genuine (`mismatch_valid`).

## Library theorems used, with their axioms

The Game files use no VCVio or ArkLib theorem. They use only Mathlib (`gcongr`, `Finset`,
`List`) and `Core/Count.lean`. `#print axioms`: `length_chainFrom` uses `[propext]`;
`chainFrom_congr` uses `[propext, Quot.sound]`; `ks_bound` uses
`[propext, sorryAx, Classical.choice, Quot.sound]`, where `sorryAx` now comes only from the nine
helper lemmas of `TableCount.lean` and `Bytes.lean`. The VCVio form would use
`OracleComp.prEvent_randomOracle_le_of_bad_queries` (`FreshQuery:510`). The earlier audit in
`security-prototypes/_agent-scratch/audit1.log` records it as usable with the standard axioms
only. I did not re-run that audit.

## Work breakdown

| Item | Lean lines | Difficulty | Depends on | Risk | Status |
|---|---|---|---|---|---|
| Chain-bookkeeping lemma (inclusion of `ks_count`) | ~700 (done) | hard | `Laws` | C11 needed | **done** (wave 2) |
| `card_badHit_le` | ~120 (done) | medium | `Core/Count`, TableCount | low | **done** (wave 2) |
| `card_coll_le` | ~110 (done) | medium | TableCount, Bytes | low | **done** (wave 2) |
| TableCount (5) and Bytes (4) lemmas | 60-120 | easy | Mathlib | low | assigned to a helper |
| Reference instance and its `Laws` | 400-700 | hard | A, B-E, F, Core | Core types now exist | open |
| VCVio restatement and bridge | 500-800 | medium | VCVio lazy RO | API drift | open |
| T4′, evaluated bound, vacuity examples | 150-250 | easy-medium | I | `batchErr` open for the deployed profile | open |
