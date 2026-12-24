# G. Games: T4, knowledge soundness (crude skeleton)

Status: crude skeleton, written on request (short docstrings, sketches of 2 to 4 lines). Files:
`formal/security/MidfallSecurity/Game/{Chain,Protocol,Experiment}.lean`, all compiling with
`cd formal/security && lake build MidfallSecurity.Game.Experiment`. Lean imports Mathlib and
`Midfall.Reference.Common.Codec` only: no VCVio, no ArkLib, no Core file other than `Core/Count`.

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
                             + #{ω | rootWins mkSetup D (reduce P toF A) ω.1 ω.2}   -- [compiled]
theorem card_badHit_le … (hb : ∀ j s ms es ch, AtMost (P.bad j s ms es ch) dmax)
    (hf : ∀ c : F, AtMost {h : H256 | toF h = c} mult) (hQ : ∀ x, (A x).Bounded Q) :
    #{BadHit} ≤ Fintype.card F * ((Q + P.k) * (dmax * mult) * 2 ^ (256 * (Q + P.k - 1)))  -- [compiled]
theorem card_coll_le … (hinit : P.init.size = 32) … :
    #{Coll} ≤ Fintype.card F * ((Q + P.k) * (Q + P.k) * 2 ^ (256 * (Q + P.k - 1)))  -- [compiled]
theorem ks_bound … :
    #{Win} ≤ |F|·(Q+k)·dmax·mult·2^(256(Q+k-1)) + |F|·(Q+k)²·2^(256(Q+k-1)) + #{rootWins (reduce A)}
                                                    -- [proved from the three lemmas above]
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

## 5. Lean sketch and what is missing

`ks_count`: `Finset.card_le_card` into a union of three filters, then `Finset.card_union_le`. The
inclusion needs a deterministic chain-bookkeeping lemma about `runStrat`, `ask` and `infoOf`, by
induction on the strategy and on `j`. This is the bulk of the work. The two count lemmas need
`Fintype.card_pi` with one coordinate restricted, plus `Finset.card_biUnion_le`. Missing:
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

## Library theorems used, with their axioms

The Game files use no VCVio or ArkLib theorem. They use only Mathlib (`gcongr`, `Finset`) and
`Core/Count.lean`. `#print axioms`: `length_chainFrom` uses `[propext]`; `chainFrom_congr` uses
`[propext, Quot.sound]`; `ks_bound` uses `[propext, sorryAx, Classical.choice, Quot.sound]`, where
`sorryAx` comes from the three sorry'd lemmas. The VCVio form would use
`OracleComp.prEvent_randomOracle_le_of_bad_queries` (`FreshQuery:510`). The earlier audit in
`security-prototypes/_agent-scratch/audit1.log` records it as usable with the standard axioms
only. I did not re-run that audit.

## Work breakdown

| Item | Lean lines | Difficulty | Depends on | Risk |
|---|---|---|---|---|
| Chain-bookkeeping lemma (inclusion of `ks_count`) | 600-900 | hard | `Laws` | definitions of `infoOf` may need adjusting |
| `card_badHit_le` | 200-300 | medium | `Core/Count` | fixing the prefix before `a t` formally |
| `card_coll_le` | 150-250 | medium | none | low |
| Reference instance and its `Laws` | 400-700 | hard | A, B-E, F, Core | Core types not yet written |
| VCVio restatement and bridge | 500-800 | medium | VCVio lazy RO | API drift |
| T4′, evaluated bound, vacuity examples | 150-250 | easy-medium | I | `batchErr` open for the deployed profile |
